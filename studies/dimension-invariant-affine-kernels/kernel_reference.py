"""Literal affine kernels and exhaustive coefficient checks for small widths."""

from functools import lru_cache
from itertools import product
from math import comb

from affine_reference import affine_spaces, modular_rank


@lru_cache(maxsize=None)
def q_binomial(d, k):
    if k < 0 or k > d:
        return 0
    if k==0 or k==d:
        return 1
    return q_binomial(d-1,k) + (1 << (d-k))*q_binomial(d-1,k-1)


def affine_counts(d,k):
    return 0 if k>d else (1 << (d-k))*q_binomial(d,k)


def literal_transform(amplitudes,prime):
    coefficients=[]
    for d,a in enumerate(amplitudes):
        prior=sum(affine_counts(d,j)*c for j,c in enumerate(coefficients))
        coefficients.append((a-prior)%prime)
    return coefficients


def literal_rank_from_coeffs(width,coefficients):
    return sum(affine_counts(width,j) for j,c in enumerate(coefficients) if c)


def brute_support(support,prime,objective):
    positions=[tuple(range(1,prime)) if wanted else (0,) for wanted in support]
    optimum=None
    for amplitudes in product(*positions):
        coefficients=literal_transform(amplitudes,prime)
        score=objective(coefficients)
        if optimum is None or score<optimum["objective"]:
            optimum={"objective":score,"amplitudes":amplitudes,"coefficients":coefficients}
    return optimum


def degree(coefficients):
    return max((j for j,c in enumerate(coefficients) if c),default=-1)


def literal_kernel_rank(width,amplitudes,prime):
    masks=sorted(affine_spaces(width))
    def value(a,b):
        overlap=a&b
        return amplitudes[overlap.bit_count().bit_length()-1] if overlap else 0
    return modular_rank([[value(a,b) for b in masks] for a in masks],prime)


def independent_lucas(d,k,m,p):
    if k>d:
        return 0
    quotient_d,r=divmod(d,m)
    quotient_k,s=divmod(k,m)
    return pow(2,d-k,p)*comb(quotient_d,quotient_k)*q_binomial(r,s)%p


def extension_transform(amplitudes, prime, extension):
    """The triangular system has prime-field entries, so solve digitwise."""
    digits = [literal_transform([(v // prime**i) % prime for v in amplitudes],prime)
              for i in range(extension)]
    return [sum(x * prime**i for i,x in enumerate(vector)) for vector in zip(*digits,strict=True)]


def brute_extension(support, prime, extension, objective):
    positions = [range(1,prime**extension) if wanted else (0,) for wanted in support]
    optimum = None
    for amplitudes in product(*positions):
        coefficients = extension_transform(amplitudes,prime,extension)
        score = objective(coefficients)
        if optimum is None or score < optimum["objective"]:
            optimum = {"objective":score,"amplitudes":amplitudes,"coefficients":coefficients}
    return optimum
