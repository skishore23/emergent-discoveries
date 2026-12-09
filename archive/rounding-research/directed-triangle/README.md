# Directed-triangle finite reproduction

A direct degree census and finite neighborhood checks recover the directed-triangle conclusion of the Caccetta–Häggkvist conjecture through order 23. A follow-up checks per-vertex incidences and gives another proof of the in- and out-regular case at order 24. Existing finite proof certificates already cover the finite scope. This archived result does not settle the general conjecture. [Prior finite certificates](https://github.com/wustep/maths/blob/main/problems/caccetta-haggkvist-k3/ATTACK.md)

```sh
c++ -O3 -std=c++17 independent-profiles.cpp -o /tmp/independent-profiles
/tmp/independent-profiles > /tmp/independent-profiles.tsv
cmp /tmp/independent-profiles.tsv independent-profiles.tsv
python3 -B independent-check.py
```

The direct enumeration checks possible local outgoing-degree profiles after rooting at a vertex of maximum outdegree. The Python checker verifies the sufficient finite inequalities for the order-23 argument.

[Order-23 derivation](research-derivation.md) · [Regular order-24 follow-up](regular-24.md)
