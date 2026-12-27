import SFT.Orientation.RetractRead
import SFT.Lift.ChartSigns

/-!
# The orientation at an object, read in two charts

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 6.6.2 and §9.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

An orientation of `Lin(f, y)` gives an orientation of each operator `S` of `Lin(f, y)` in a chart point `p` (`readOr`). It also has a reading as an orientation of an operator `T`, which represents `Lin(f, y)` in another chart point `p'` up to compact operators (`Reads`).

* **`Reads.exists_glue_readOr`**: the transition map from `p` to `p'`, followed by the coordinates of the second reading, takes `S` to `T` up to a compact operator and the first orientation to the second.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Module
open Polyfold Polyfold.StrongRetr Polyfold.SBLocalization

noncomputable section

universe u

namespace SFT

open SFT.Orientation

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hs : A.B.HasScPlusSectionsThrough)
  {p p' : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f)
  {X₂ Y₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
  {a' : ↥p'.T ≃L[ℝ] X₂} {b' : ↥p'.K ≃L[ℝ] Y₂} {T' : FredholmOp X₂ Y₂}

/-- **An orientation at `y`, read in the chart point `p` and in a reading at `p'`.** -/
theorem Reads.exists_glue_readOr (h : SFT.Reads p' hf a' b' T') {r : Orx f hf (A.X.PObj.levelVal 1 x) hys} {o : Orientation.Or T'} (hr : h.toOrx hys hs o = r) :
    ∃ n : Orientation.Near ((p.transferT p').trans a') ((p.transferK p').trans b') (ptOpr hf p hS) T', glue n (Polyfold.SBLocalization.readOr hf hys r hS) = o := by
  have hL' := p.conj_mem_linSet p' hf hys hS
  have n : Orientation.Near (p.transferT p') (p.transferK p') ⟨S, p.isFredholm_of_mem_linSet hf S hS⟩ ⟨_, p'.isFredholm_of_mem_linSet hf _ hL'⟩ := near_of_eq (p.transfer_conj_apply p' S)
  let c := orPt A.B _ hys
  let r₁ := c.orTransfer p hf hys r
  have h1 : p'.orTransfer c hf hys (p.orTransfer p' hf hys r₁) = r := by
    have e1 : p.orTransfer p' hf hys r₁ = c.orTransfer p' hf hys r := Equiv.congr_fun (c.orTransfer_trans p p' hf hys) r
    rw [e1]
    exact (Equiv.congr_fun (c.orTransfer_trans p' c hf hys) r).trans (Equiv.congr_fun (c.orTransfer_self hf hys) r)
  have h2 : glue (h _ hL') (p.orTransfer p' hf hys r₁ ⟨_, hL'⟩) = o := (h.toOrx_eq_iff hys hs o _ hL').1 (hr.trans h1.symm)
  have h3 : p.orTransfer p' hf hys r₁ ⟨_, hL'⟩ = glue n (r₁ ⟨S, hS⟩) := (p.orTransfer_apply p' hf hys r₁ hS).trans (glue_eq_conjOr n (p.transfer_conj_apply p' S) _).symm
  refine ⟨n.trans (h _ hL'), ?_⟩
  refine Eq.trans ?_ ((congrArg (glue (h _ hL')) h3).symm.trans h2)
  exact (glue_glue n (h _ hL') (n.trans (h _ hL')) _).symm

end SFT

