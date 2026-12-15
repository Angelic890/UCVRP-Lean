# Correspondence with the manuscript

## Two views of feasible routes

A route starts at the depot, follows the customer list in order and returns to the depot. The predicate **Sol** uses a real number as an upper bound. Its rules admit one capacity-feasible route, concatenate two families, permute customer labels in the accounting list, and increase the upper bound. Permuting that list leaves the actual route orders intact. The statements **Sol.sound** and **complete** translate between this representation and ordinary route lists. The latter use **Valid**. For distinct input customer identifiers, a permutation of the input list ensures exact coverage and unsplittable service.

## Lemma 2

The marker splits the original tour into two arms, one of which is read in reverse order. **armTile** subdivides an interval of length $1-u$. Its area is the interval length times the sum of the arm prices. On each open cell, the stored value bounds the excess cost of a feasible partial partition. **reflectCells** compares two subdivisions after reflecting one arm. If every admissible offset cost strictly more than the budget, the sum of the two areas and the marker contribution would exceed its bound. The proof handles zero-length subintervals separately. A witness in an open cell suffices. No assumption about the choice of an endpoint is needed.

## Lemma 3

**Formal representation.** A wing has a distinguished marker occurrence. Its initial path goes from the marker to the depot. A leaf may be inserted at an existing nondepot occurrence. This inductive description stores the cost and an order for shortcutting. Two wings form a block with one marker, counted once in each wing. Their costs $D,F$ include the depot edges. The block weight is $2(D+F)-L_v$.

A **Cover** counts the selected markers once and the other customer occurrences twice. In particular a selected marker has no further occurrence outside its two distinguished positions. **cover_iff** proves that the possible weights are unchanged by specifying which of each pair of copies to keep. **Basis.extract** derives marked tours. **Ref.bid** gives a competing basis from each reference family by duplicating nonmarker visits consecutively. **minimumBasis** bounds the possible weights by a finite set of sums of edge and reward terms. These are ordinary mathematical existence proofs.

**Informal correspondence with the graphs in Section 3.** The following link to the graph presentation is outside the Lean theorem. Delete both depots from the two spanning trees of a parity basis. The remaining forest is common to the two graphs because each selected customer line contributes the same edge to both. Each forest component has exactly one edge to each depot. Connectivity gives at least one and acyclicity gives at most one. The second depot edges pair the components by markers. In the first graph, the path from the marker to the depot is unique. Grow the remaining branches away from this path in parent-before-child order. The result has the form of a wing.

Conversely, label the two occurrences of each customer with distinct copy signs. Use every nondepot edge in both graphs. In the first graph, pair the two depot attachments of each block. In the second graph, select its marker line. Each component receives one attachment in each graph, so the resulting graphs are spanning trees. Pairing the attachments in the first graph differently cannot alter their total weight. Thus the component description preserves the relevant objective value. This reasoning explains why the formal file can start from paired components without representing raw multigraphs.

## Lemma 5 and Proposition 6

**Matching** is a collection of disjoint positive-saving pairs and skipped vertices. The proof of **solutionA** zeroes the matched demands on the full customer set, partitions the marked tours and shortcuts the matched occurrences. It restores those customers on their own pair routes. **solutionB** uses demand-dependent rewards. **Ledger.bids** selects a competing pair on each reference route whenever the saving bound is positive. It also constructs the two competing bases. A route with no pair contributes zero pair savings.

**proposition6_max** takes only the individual demand and radius bounds and the total load bound. It evaluates all maxima including the empty-pair convention. The main proof uses **proposition6** in cost units. It handles a zero maximum radius separately, caps the demands at $1/2$, accounts for the removed load and proves a bound on the sum of the excesses. There are at most three capped demands greater than $b$. The four possible counts are handled in **excess**. This proof differs from the manuscript's case analysis.

## Theorem 1

The comparison holds for every feasible family, including one of zero cost. The two candidate bounds are derived before the comparison family is fixed. The proof separately establishes that candidates exist and that every pair meeting those bounds satisfies the approximation guarantee after taking the cheaper member. The formalization proves a relation on route families. It does not implement a solver or prove a complexity bound for one.
