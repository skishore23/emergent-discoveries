"""Native affine indicator matrices and independent finite-field rank bounds."""

from math import comb

from affine_reference import affine_spaces, modular_rank
from kernel_reference import affine_counts, literal_transform


def indicator(width, bits):
    masks=sorted(affine_spaces(width))
    return [[bits[(a & b).bit_count().bit_length()-1] if a & b else 0
             for b in masks] for a in masks]


def boolean_rank(width,bits,prime):
    coefficients=literal_transform(bits,prime)
    return sum(affine_counts(width,j) for j,value in enumerate(coefficients) if value)


def power_bound(rank,prime,extension):
    return comb(rank+prime-2,prime-1)**extension


def lower_rank(indicator_rank,prime,extension):
    low,high=0,indicator_rank
    while low<high:
        middle=(low+high)//2
        if power_bound(middle,prime,extension)>=indicator_rank:
            high=middle
        else:
            low=middle+1
    return low


def prime_field_power(matrix,prime):
    return [[pow(value,prime-1,prime) for value in row] for row in matrix]


def extension_nine_mul(first,second):
    a,b=first%3,first//3
    c,d=second%3,second//3
    return (a*c-b*d)%3 + 3*((a*d+b*c)%3)


def extension_nine_power(matrix,exponent):
    def power(value):
        result=1
        for _ in range(exponent):
            result=extension_nine_mul(result,value)
        return result
    return [[power(value) for value in row] for row in matrix]


def extension_nine_rank(matrix):
    # Restriction of scalars turns multiplication by a+bi into a 2x2 block.
    block=[]
    for row in matrix:
        upper, lower = [], []
        for value in row:
            real, imaginary = value % 3, value // 3
            upper.extend((real, -imaginary % 3))
            lower.extend((imaginary, real))
        block.extend((upper, lower))
    rank=modular_rank(block,3)
    assert rank%2==0
    return rank//2
