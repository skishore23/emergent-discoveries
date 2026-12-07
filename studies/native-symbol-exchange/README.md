# Whole-unit symbol exchange and Latin witness capacity

A catalogue has two rows and two columns. The diagonal records carry symbol s and the other two carry symbol t. Start with one copy of each off-diagonal record. Replace that load with one copy of each diagonal record. Every row and column total is preserved, and the exchange transfers two units from t to s. Half of each original load would transfer one unit. Whole-unit amounts cannot do so because any equal-margin difference is an integer multiple of the alternating four-edge cycle.

The loader knows each named record and can use it any nonnegative integer number of times. The verifier checks both original load vectors, their equal row and column totals, and the exact symbol change. It can disprove a claimed smaller transfer with a certificate on the original symbols.

## Exact orders and ordered witnesses

Orient the records from row to column. Differences between loads with equal row and column totals are integral circulations in this graph. Map the fundamental cycles to the symbol differences they produce. The least positive transfer from t to s is the order of the difference of their generators in the quotient by the integer span of the cycle images. Infinite order means no positive transfer is possible. A finite order can exceed one even when a rational unit transfer exists. [Proof and reconstruction](PROOF.md)

For a complete Latin table of order at least six, the following conditions are equivalent:

- The original ordered-witness capacity is eight.
- Some two named symbols admit a unit exchange.
- The table is outside the abelian group isotope class.

A noncommuting normalized pivot yields the same six named records for both a unit exchange and an ordered tail. Completeness supplies the first two original witnesses needed to reach eight. A further closure rule predicts exactly *which* symbol pairs exchange one unit, using the pivot defects and their translations. With incomplete catalogues the prefix can fail. Two held-out catalogues have the same unit exchange and menu capacities seven and eight. A long original exchange may also have no six-cell core. [Archived six-cell criterion](../latin-witness-capacity/README.md)

## Independent checks

The frozen study checked 15 catalogues, 26 exact integer-order queries and 122 complete-table pair decisions for the translation closure. It verified 24 whole-unit load pairs, two infinite-order obstructions and eight sparse menu capacities. On the five complete tables, the independent normalized-law comparator and the original certificates agreed. The exact normal-form and original integer controls agree on the verified decisions. Mathematical priority and comparative discovery advantage remain open. [Checks](heldout-summary.json) · [Full replay](verification.json)

Universal abelian presentations of partial Latin tables and normal forms of integer lattices are established mathematics. The theorem here connects their exact orders and original load witnesses to the complete-table 7/8 classification and the sparse prefix boundary. [Universal abelian presentations](https://arxiv.org/abs/1112.5423) · [Smith forms and Latin trades](https://arxiv.org/abs/0807.2707)

## Reproduce

```sh
python3.13 -m pip install z3-solver==4.16.0.0
cd studies/native-symbol-exchange
python3.13 -B exchange_score.py --candidate exchange.py --packet frozen-packet.json
```

The candidate uses the Python standard library. The independent checks use Z3 for exact named-record equations. The freeze record and import erratum retain the original seed and checking rules. [Freeze](freeze-review.json) · [Erratum](freeze-erratum.json)
