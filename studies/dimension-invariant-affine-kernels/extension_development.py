"""Exhaustively verify the documented same-characteristic field example."""

from itertools import product
import json

from kernel_reference import affine_counts


def minimum_degree(extension):
    p=3
    scalars=list(product(range(p),repeat=extension))
    for length in range(5):
        degrees=range(length)
        matrix=[[affine_counts(d,j)%p for j in degrees] for d in range(6)]
        for coeffs in product(scalars,repeat=length):
            support=[
                any(sum(a*value[coordinate] for a,value in zip(row,coeffs,strict=True))%p
                    for coordinate in range(extension)) for row in matrix
            ]
            if support==[False,True,True,True,True,True]:
                return {"degree":length-1,"base":2**length,"coefficients":coeffs}
    raise AssertionError("No supporting kernel")


def main():
    f3=minimum_degree(1)
    f9=minimum_degree(2)
    assert f3["degree"]==3 and f3["base"]==16
    assert f9["degree"]==2 and f9["base"]==8
    print(json.dumps({"prime-field":f3,"extension-field":f9},indent=2))


if __name__=="__main__":
    main()
