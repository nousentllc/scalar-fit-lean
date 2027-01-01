# Sharp minimax error for monotone predictions on finite menus

Justin Candler · [Article, v0.5](https://doi.org/10.5281/zenodo.25310758) · [Original Lean supplement](https://doi.org/10.5281/zenodo.25310779)

How accurately can one score rank a collection of portfolios if every operating regime has its own risk curve? A single conflict statistic gives both the best symmetric error and the best conservative error. The certificate applies to arbitrary families of rankings, even an infinite family, when the sets of regimes and portfolios are nonempty and finite.

## Review the two statements

Read [Challenge.lean](Challenge.lean) before opening [Solution.lean](Solution.lean). They are separate modules with the same two definitions and theorem signatures. The challenge is extracted from the same development. It is not independently authored. Its two intentional proof holes are excluded from the proof module.

Let A index alternatives and J index regimes. For each j and x the unknown loss lies between l(j,x) and u(j,x). A high score means lower predicted loss. Each regime may have a different decreasing prediction, with ties required to agree. Let a be the tolerated underestimate and b the tolerated overestimate.

* **Fit.fixed.** For a fixed score s, a prediction exists exactly when u(j,y) − l(j,x) ≤ a+b whenever s(x) ≤ s(y). The prediction must lie between u(j,x)−a and l(j,x)+b. Take the largest upper endpoint among alternatives scoring at least as highly as x, then subtract a. This is the smallest feasible decreasing prediction. The equivalence itself needs no endpoint-order assumption.
* **Fit.minimax.** W indexes a nonempty score family. The least common conflict bound d is attained because every possible maximum belongs to a finite list of endpoint differences. Diagonal comparisons and ordered endpoints force d ≥ 0. Feasibility is exactly d ≤ a+b. Equal tolerances give d/2, and setting a to zero gives d. Since the comparison uses weak inequalities, equality is feasible in both cases.

For example, two tied alternatives with exact losses 1 and 5 force a common prediction. The smallest symmetric error is 2 at prediction 3. A conservative prediction must be at least 5, so its least worst overestimate is 4. This also shows why discarding ties or changing d/2 to d/3 would fail.

## Correspondence to section 3, equation (1) and Theorem 1

* R is a linearly ordered field in Lean's Std interfaces. The real ordered-field interpretation and the admissible weight family are mathematical specializations. This project does not import Mathlib or instantiate a particular real implementation.
* The explicit covering lists enumerate all alternatives and all regime/alternative/alternative triples. Repetitions are harmless. The three supplied witnesses rule out empty types in the minimax assertion. No compactness or finiteness of W is assumed. To recover the paper's optimization, choose W to consist exactly of admissible weights and s to evaluate their common score.
* Lean's predictions are indexed by portfolios. Both comparison directions hold at equal scores, forcing equal predictions. They therefore define a function on the finite score image. Extend it by holding each value up to the next score and taking the first value below the minimum. Conversely, a decreasing curve restricts to these predictions. This extension argument is informal. The worst deviations over a closed interval occur at its endpoints.
* Only these two statements are submitted for comparison. The comparison certificate in Theorem 2, further results, the data, power-flow assumptions and numerical estimates are outside this entry. No priority claim for the order-theoretic techniques is intended.

## Reproduce

From a clean checkout with Lean 4.36.0, place the matching checker binaries on PATH. Run on Linux with bubblewrap and permitted namespaces.

    export PATH="$(lean --print-prefix)/bin:$PATH"
    lake comparator --json
    lake build Solution
    lake env lean --stdin <<'LEAN'
    import Solution
    #print axioms Fit.fixed
    #print axioms Fit.minimax
    LEAN

Comparator checks agreement of the selected theorem types and their proof dependencies. Read the definitions in both files as part of a semantic audit. A build alone cannot certify the correspondence to the paper.

## Provenance

The proof comes from formal/Fit.lean in the author's cited supplement. This adaptation adds a module header and public visibility to the original development. The source is distributed under [CC BY 4.0](LICENSE). The article credits ChatGPT with assistance on mathematical arguments, examples, writing and verification, and Gemini with criticism of a summary. GPT-6 in Codex prepared this adaptation and local checks. The project does not claim independent human review or registration.

## Local preflight on 31 December 2026

The Lean 4.36.0 Challenge and Solution were built separately. Comparator accepted their exports on macOS without a Linux sandbox. The same Solution export passed leanchecker-paranoid, Lean4Lean, NanoDa, con-leche and con-ron. The only reported axioms were propositional extensionality, classical choice and quotient soundness. A separate agent check compared both statements with the published v0.5 article and made 209,952 direct feasibility comparisons on three-alternative examples. This finite check covers ties, interval widths and asymmetric tolerances. It does not certify the general theorem or any physical application. No independent human review is claimed.
