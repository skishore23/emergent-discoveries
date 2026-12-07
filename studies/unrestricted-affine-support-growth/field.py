"""Small finite fields with canonical base-p polynomial coefficients."""

class Field:
    def __init__(self, p, modulus):
        if type(p) is not int or not 3 <= p <= 79 or any(p % d == 0 for d in range(2, p)):
            raise ValueError("expected an odd prime at most 79")
        if (not isinstance(modulus, list) or not 2 <= len(modulus) <= 5
                or modulus[-1] != 1 or any(type(c) is not int or not 0 <= c < p for c in modulus)):
            raise ValueError("expected a monic polynomial over the prime field")
        a = len(modulus) - 1
        q = p**a
        if q > 81:
            raise ValueError("field size exceeds 81")
        self.p, self.a, self.q = p, a, q
        self.digits = [tuple(x // p**j % p for j in range(a)) for x in range(q)]
        self.product = [[self.multiply(x, y, modulus) for y in range(q)] for x in range(q)]
        self.inverse = [0]
        for x in range(1, q):
            if 1 not in self.product[x]:
                raise ValueError("reducible field modulus")
            self.inverse.append(self.product[x].index(1))
        self.subtract = [
            [sum((u-v) % p * p**j for j, (u, v) in enumerate(zip(x, y))) for y in self.digits]
            for x in self.digits
        ]

    def multiply(self, x, y, modulus):
        p, a = self.p, self.a
        coefficients = [0] * (2*a-1)
        for i, u in enumerate(self.digits[x]):
            for j, v in enumerate(self.digits[y]):
                coefficients[i+j] += u*v
        for i in range(2*a-2, a-1, -1):
            for j in range(a):
                coefficients[i-a+j] -= coefficients[i] * modulus[j]
        return sum(coefficients[j] % p * p**j for j in range(a))

    def rank(self, matrix):
        pivots = {}
        for original in matrix:
            row = list(original)
            for i, x in enumerate(row):
                if not x:
                    continue
                if i not in pivots:
                    pivots[i] = (row, self.inverse[x])
                    break
                pivot, inverse = pivots[i]
                products = self.product[self.product[x][inverse]]
                for j in range(i, len(row)):
                    row[j] = self.subtract[row[j]][products[pivot[j]]]
        return len(pivots)
