"""Replay the ordered six-cycle example over F3[theta]/(theta^3-theta-1)."""
from itertools import product


def add(x, y):
    return sum(((x // 3**i + y // 3**i) % 3) * 3**i for i in range(3))


def multiply(x, y):
    x_digits = [x // 3**i % 3 for i in range(3)]
    y_digits = [y // 3**i % 3 for i in range(3)]
    coeffs = [0] * 5
    for i, a in enumerate(x_digits):
        for j, b in enumerate(y_digits):
            coeffs[i + j] += a * b
    for degree in (4, 3):
        coeffs[degree - 3] += coeffs[degree]
        coeffs[degree - 2] += coeffs[degree]
    return sum((coeffs[i] % 3) * 3**i for i in range(3))


def power(x, exponent):
    value = 1
    for _ in range(exponent):
        value = multiply(value, x)
    return value


alphabet = range(1, 27)
table = {}
inverse = {}
for row in alphabet:
    if power(row, 13) == 1:
        for symbol in alphabet:
            column = add(symbol, multiply(row, power(symbol, 3)))
            table[row, column] = symbol
            inverse[row, symbol] = column
    else:
        for column in alphabet:
            symbol = multiply(row, column)
            table[row, column] = symbol
            inverse[row, symbol] = column
assert len(table) == len(inverse) == 26**2

left = right = (1, 3, 9)
observed = tuple((table[left[i], right[i]], table[left[(i + 1) % 3], right[i]]) for i in range(3))
assert observed == ((2, 20), (11, 7), (10, 21))

answers = []
for rows in product(alphabet, repeat=3):
    columns = tuple(inverse[rows[i], observed[i][0]] for i in range(3))
    if all(table[rows[(i + 1) % 3], columns[i]] == observed[i][1] for i in range(3)):
        answers.append((rows, columns))
assert answers == [(left, right)]

slope, intercept = 1, 0
for u, v in observed:
    ratio = multiply(u, power(v, 25))
    local_slope = power(ratio, 3)
    slope = multiply(local_slope, slope)
    intercept = add(multiply(local_slope, intercept), multiply(add(ratio, 2), power(v, 24)))
assert (slope, intercept) == (13, 24)
print(f"Output {observed}, return ({slope}, {intercept}), exactly one original assignment.")
