# Matching dense exact nulls

**Open question at this checkpoint.** Can a price-preserving
automorphism of the observable coin logic carry any dense exact
null to any other? The [existing classification](COIN_LOGIC.md)
matches the measured logics without specifying where a particular
null goes.

The following steps towards a relative classification are checked
in Lean. The final matching argument is still a proposal.

## Checked local results

Work in a clopen-generated σ-frame with a faithful finite law and
no sublocale atoms. Write $p$ for outer price, $T$ for a dense
null countable intersection of opens and $B$ for a clopen cell.

1. **Every closed part can be divided at an arbitrary price by an
   ambient clopen.** Given a closed $F$ and $0\le r\le p(F)$ there
   is a clopen $C$ with $p(F\wedge C)=r$. Pass to the quotient at
   $F$, divide there and separate the two closed pieces back in the
   ambient logic. See [ClosedConstraints](../LocaleLean/Integration/ClosedConstraints.lean)
   and [ClosedDivisibility](../LocaleLean/Integration/ClosedDivisibility.lean),
   especially `Splittable.cut_closed`.
2. **Two closed requirements can be met at once.** If disjoint
   closed $P,Q\le B$ have $p(P)<r$ and $p(Q)<p(B)-r$, some clopen
   $C\le B$ contains $P$, misses $Q$ and costs exactly $r$. Separate
   them, choose cheap clopen neighbourhoods on the two sides, then
   fill the available space. If a closed part misses $T$, its
   price inside every nonempty cell is strictly smaller than the
   cell price. See [PrescribedClopens](../LocaleLean/Integration/PrescribedClopens.lean)
   and [ClosedMargins](../LocaleLean/Integration/ClosedMargins.lean).
3. **The exterior can be exhausted with controlled overlaps.**
   Write $T=\bigwedge_n O_{u_n}$. For each $n$ cover the open
   $\bigwedge_{k<n}u_k$ by countably many clopens. Intersect each
   with the closed complement of $O_{u_n}$. Enumerate the resulting
   closed pieces as $R_i$. A region lies below $T$ exactly when
   it misses every $R_i$. Pieces for different first failures are
   disjoint. On each $R_i$ every other piece is cut out by an
   ambient clopen. This proof uses no distribution of finite meets
   over arbitrary joins. See [ClosedLayers](../LocaleLean/Integration/ClosedLayers.lean).
4. **Fresh closed pieces are available at any strictly feasible
   price.** Call a closed $F$ eligible if it misses $T$ and its
   trace on each $R_i$ is cut out by a clopen. Eligibility is stable
   under finite joins and clopen cuts. Removing an eligible part
   from $R_i$ leaves another eligible part. For any closed $F$ and
   $0\le r<p(B)-p(F\wedge B)$ there is an eligible $G\le B$
   disjoint from $F$ with $p(G)=r$. The key estimate is obtained
   by applying continuity from above to the directed family of
   complements of eligible parts. See [LayerSelection](../LocaleLean/Integration/LayerSelection.lean),
   `Layers.approx` and `Layers.available`.

## Where to resume

Assume countable bases. Try to extend the
[finite matching argument](../LocaleLean/Integration/MatchingTests.lean)
with a second finite list of pairs of eligible closed parts, disjoint
on each side. Require equality of the prices of all paired clopen
cells, both globally and on every paired closed part.

* When adding a clopen test, divide the protected parts of each
  target cell at the prices specified on the source side. Collect
  the chosen and rejected pieces separately as $P,Q$. Use the
  strict gaps on the source side to interpolate on the target.
  Treat empty or full cuts separately.
* When adding the remainder of a new $R_i$, use fresh eligible
  pieces in each target cell and take their finite join.
* Alternate both operations in both directions. Check that the
  resulting isomorphism of measured logics transports **each**
  protected restriction of the law. Faithfulness should then
  identify the paired closed parts by their zero opens. Exhaustion
  on both sides would identify the two specified nulls.

The simultaneous finite invariant and its passage to the limit still
need proof. A further question is transitivity on all nonempty
exact nulls using price-preserving **region** automorphisms. Logic
automorphisms preserve density, so that larger question needs a
separate reduction.
