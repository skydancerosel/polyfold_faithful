import GWMemoir.General.BubbleTreeState

/-!
# Compactness for sequences of noded surfaces: the statement

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2.  Sequences of noded
surfaces, stable or not, with bounded numbers of components and nodal pairs and bounded arithmetic genus have
subsequences which are presented by glued surfaces `S_{c_n}`, `c_n → 0`, of one noded surface.

* `DomainCompactness m`: the statement, for `m` ordered marked points.
-/

set_option autoImplicit false

open Set

namespace GWMemoir.General

/-- **Compactness of the domains**: if the numbers of the components and of the nodal pairs and the
arithmetic genera of the noded surfaces `Y_n` are bounded, a subsequence is a sequence of glued surfaces of one
noded surface, which need not be stable. -/
def DomainCompactness (m : ℕ) : Prop :=
  ∀ (N : ℕ) (Y : ℕ → NodalSurface m), (∀ n, Nat.card (ConnectedComponents (Y n).S) ≤ N) →
    (∀ n, (Y n).nodes.ncard ≤ N) → (∀ n, (Y n).arithGenus ≤ N) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (GluedSeq fun n => Y (φ n))

end GWMemoir.General
