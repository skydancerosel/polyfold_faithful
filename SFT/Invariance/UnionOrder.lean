import SFT.Invariance.BlockExp
import SFT.Invariance.UnionLabels
import SFT.Invariance.UnionSetup
import SFT.Invariance.FrameDegPath
import SFT.SectionIndex.ParityIndex

/-!
# The order of the ends at a union of two parts with a common part

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7 and 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

`α = W₁ ∪ W₂` is a building in two parts whose common part has no free punctures. The ends of `W_i` are `P_i`, `N_i`.

* `Weyl.koszulExp_middle`: the sign of the change from `P₂ N₂ P₁ N₁` to `P₂ P₁ N₂ N₁` is `(-1)^{|N₂||P₁|}`. **`Weyl.koszulExp_union`**: if `|P₂| + |N₂|` is even, it is the sign of the change from `P₂ P₁ N₂ N₁` to `P₁ N₁ P₂ N₂`. `Weyl.koszulExp_union_ne`: for `|P₂| + |N₂|` odd this does not hold, with one odd letter in `P₂` and one in `P₁`.
* **`Building.faceSign_empty_eq_koszul`**: the sign `faceSign` of the empty matching is this sign, for the ends as points of `α`.
* `hasInd_of_reads`: the index of a building from an operator which is onto and reads an element of `Lin(f, x)`.
* **`wpar_eq_zero_of_common`**: if the operators at `W₂` and at `W₁ ∩ W₂` are onto with kernels of the same dimension, then `|P₂| + |N₂|` is even.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

/-! ## 1. The words -/

namespace Weyl

variable {L : Type*} [DecidableEq L] (π : L → ZMod 2) {P₁ N₁ P₂ N₂ : List L}

/-- The change from `P₂ N₂ P₁ N₁` to `P₂ P₁ N₂ N₁` has the sign `(-1)^{|N₂||P₁|}`. -/
theorem koszulExp_middle (hn : (P₂ ++ N₂ ++ P₁ ++ N₁).Nodup) : koszulExp π (P₂ ++ N₂ ++ P₁ ++ N₁) (P₂ ++ P₁ ++ N₂ ++ N₁) = wpar π N₂ * wpar π P₁ := by
  have e : ∀ B C : List L, P₂ ++ B ++ C ++ N₁ = P₂ ++ (B ++ C) ++ N₁ := fun _ _ => by simp
  rw [e] at hn
  rw [e, e, koszulExp_append _ _ _ List.perm_append_comm hn, koszulExp_swap _ (List.nodup_append'.1 (List.nodup_append'.1 hn).1).2.1]

/-- **The order of the ends of a union.** -/
theorem koszulExp_union (hn : (P₂ ++ N₂ ++ P₁ ++ N₁).Nodup) (h : wpar π (P₂ ++ N₂) = 0) :
    koszulExp π (P₂ ++ P₁ ++ (N₂ ++ N₁)) ((P₁ ++ N₁) ++ (P₂ ++ N₂)) = koszulExp π (P₂ ++ N₂ ++ P₁ ++ N₁) (P₂ ++ P₁ ++ N₂ ++ N₁) := by
  have p1 : (P₂ ++ N₂ ++ P₁ ++ N₁).Perm (P₂ ++ P₁ ++ N₂ ++ N₁) := by
    rw [show P₂ ++ N₂ ++ P₁ ++ N₁ = P₂ ++ (N₂ ++ P₁) ++ N₁ by simp, show P₂ ++ P₁ ++ N₂ ++ N₁ = P₂ ++ (P₁ ++ N₂) ++ N₁ by simp]
    exact (List.perm_append_comm.append_left _).append_right _
  have hn' : ((P₂ ++ N₂) ++ (P₁ ++ N₁)).Nodup := by simpa only [List.append_assoc] using hn
  have p2 : (P₂ ++ N₂ ++ P₁ ++ N₁).Perm ((P₁ ++ N₁) ++ (P₂ ++ N₂)) := by
    rw [show P₂ ++ N₂ ++ P₁ ++ N₁ = (P₂ ++ N₂) ++ (P₁ ++ N₁) by simp]; exact List.perm_append_comm
  have h1 := koszulExp_trans π p1.symm p2 (p1.nodup_iff.1 hn)
  have h2 : koszulExp π (P₂ ++ N₂ ++ P₁ ++ N₁) ((P₁ ++ N₁) ++ (P₂ ++ N₂)) = 0 := by
    rw [show P₂ ++ N₂ ++ P₁ ++ N₁ = (P₂ ++ N₂) ++ (P₁ ++ N₁) by simp, koszulExp_swap π hn', h, zero_mul]
  rw [h2, add_zero, koszulExp_comm π p1.symm (p1.nodup_iff.1 hn)] at h1
  rw [← List.append_assoc]
  exact h1

/-- The condition of `koszulExp_union` cannot be left out: one odd letter in `P₂` and one in `P₁`. -/
theorem koszulExp_union_ne : koszulExp (fun _ : Bool => 1) ([true] ++ [false] ++ ([] ++ [])) (([false] ++ []) ++ ([true] ++ [])) ≠ koszulExp (fun _ : Bool => 1) ([true] ++ [] ++ [false] ++ []) ([true] ++ [false] ++ [] ++ []) := by
  have h1 : koszulExp (fun _ : Bool => 1) ([true] ++ [false]) ([false] ++ [true]) = 1 := (koszulExp_swap _ (by decide)).trans (by simp)
  have h2 : koszulExp (fun _ : Bool => 1) [true, false] [true, false] = 0 := koszulExp_self _ (by decide)
  exact fun h => one_ne_zero (h1.symm.trans (h.trans h2))

end Weyl

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J} {bp : orbits H → Q}

/-! ## 2. The ends as points of the building -/

namespace Building

variable {α : Building H 3 (δ.δ 0).δ} {W₁ W₂ : Set α.dom.S} (par : orbits H → ZMod 2)

/-- The parities of the ends of a part are those in the building. -/
theorem wpar_map_partIncl {W : Set α.dom.S} (h : α.data.IsPart W 0 0) (l : List (part h).dom.S) : Weyl.wpar (ptPar par α) (l.map (partIncl h)) = Weyl.wpar (ptPar par (part h)) l := by
  unfold Weyl.wpar
  rw [List.map_map]
  rfl

/-- The ends of two parts whose common part has no free punctures, in a building with one floor and without trivial cylinders, are different points. -/
theorem nodup_union (h0 : α.data.top = 0) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0)
    (hN : (part hc).data.neg = ∅) (hP : (part hc).data.pos = ∅) (d₁ : Deco bp (part h₁)) (d₂ : Deco bp (part h₂)) :
    (d₂.P.map (partIncl h₂) ++ d₂.N.map (partIncl h₂) ++ d₁.P.map (partIncl h₁) ++ d₁.N.map (partIncl h₁)).Nodup := by
  have hp : α.IsPlain := ⟨h0, hcyl⟩
  have nd : ∀ {β : Building H 3 (δ.δ 0).δ} (a : Deco bp β), (a.P ++ a.N).Nodup := fun {β} a => List.nodup_append.2 ⟨a.nodupP, a.nodupN, fun x hx y hy hxy =>
      Set.disjoint_left.1 β.isBuilding.neg_pos ((a.memN y).1 hy) (hxy ▸ (a.memP x).1 hx)⟩
  rw [show d₂.P.map (partIncl h₂) ++ d₂.N.map (partIncl h₂) ++ d₁.P.map (partIncl h₁) ++ d₁.N.map (partIncl h₁) = (d₂.P ++ d₂.N).map (partIncl h₂) ++ (d₁.P ++ d₁.N).map (partIncl h₁) by simp]
  refine List.nodup_append'.2 ⟨(nd d₂).map (partIncl_injective h₂), (nd d₁).map (partIncl_injective h₁), fun x hx hx' => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y', hy', e⟩ := List.mem_map.1 hx'
  have h3 : partIncl h₁ y' ∈ α.data.pos ∨ partIncl h₁ y' ∈ α.data.neg := (List.mem_append.1 hy').imp (fun h => (hp.pos_part h₁ y').2 ((d₁.memP y').1 h)) fun h => (hp.neg_part h₁ y').2 ((d₁.memN y').1 h)
  exact notMem_common h0 hcyl hc hN hP h3 (mem_of_partIncl h₁ y') (e ▸ mem_of_partIncl h₂ y)

/-- **The sign of the empty matching at a union**: the change from `P₂ N₂ P₁ N₁` to `P₂ P₁ N₂ N₁`, for the ends as points of `α`. -/
theorem faceSign_empty_eq_koszul [DecidableEq α.dom.S] (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (d₁ : Deco bp (part h₁)) (d₂ : Deco bp (part h₂))
    (hn : (d₂.P.map (partIncl h₂) ++ d₂.N.map (partIncl h₂) ++ d₁.P.map (partIncl h₁) ++ d₁.N.map (partIncl h₁)).Nodup) :
    faceSign (emptyMatching (part h₁) (part h₂)) d₁ d₂ par = Weyl.χ (Weyl.koszulExp (ptPar par α) (d₂.P.map (partIncl h₂) ++ d₂.N.map (partIncl h₂) ++ d₁.P.map (partIncl h₁) ++ d₁.N.map (partIncl h₁))
      (d₂.P.map (partIncl h₂) ++ d₁.P.map (partIncl h₁) ++ d₂.N.map (partIncl h₂) ++ d₁.N.map (partIncl h₁))) := by
  rw [faceSign_empty, Weyl.koszulExp_middle _ hn, wpar_map_partIncl, wpar_map_partIncl]

/-- **The sign of the empty matching at a union is the sign of the change from `P₂ P₁ N₂ N₁` to `P₁ N₁ P₂ N₂`**, if the sum of the parities at the ends of `W₂` is even. -/
theorem faceSign_empty_eq_koszul' [DecidableEq α.dom.S] (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (d₁ : Deco bp (part h₁)) (d₂ : Deco bp (part h₂))
    (hn : (d₂.P.map (partIncl h₂) ++ d₂.N.map (partIncl h₂) ++ d₁.P.map (partIncl h₁) ++ d₁.N.map (partIncl h₁)).Nodup) (h : Weyl.wpar (ptPar par (part h₂)) (d₂.P ++ d₂.N) = 0) :
    faceSign (emptyMatching (part h₁) (part h₂)) d₁ d₂ par = Weyl.χ (Weyl.koszulExp (ptPar par α) (d₂.P.map (partIncl h₂) ++ d₁.P.map (partIncl h₁) ++ (d₂.N.map (partIncl h₂) ++ d₁.N.map (partIncl h₁)))
      ((d₁.P.map (partIncl h₁) ++ d₁.N.map (partIncl h₁)) ++ (d₂.P.map (partIncl h₂) ++ d₂.N.map (partIncl h₂)))) := by
  rw [faceSign_empty_eq_koszul par h₁ h₂ d₁ d₂ hn, Weyl.koszulExp_union _ hn]
  rw [← List.map_append, wpar_map_partIncl, h]

end Building

/-! ## 3. The parity of the ends of a part -/

variable [HasProperEmbedding E Q] {R : CRRep δ} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

include hF in
/-- **The index from an operator which is onto**: `L` reads an element of `Lin(∂̄_J̃, y)`, is onto, and its kernel has dimension `m`. Then the building over `y` has the index `m + 1`. -/
theorem hasInd_of_reads {β : Building H 3 (δ.δ 0).δ} {y : R.S.A.X.PObj.Level 1} (hy : R.g (R.S.A.X.PObj.levelVal 1 y) = buildingClass δ β) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet)
    {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y)} {L : Op R y} (hL : ∃ S ∈ p.linSet R.F, Reads p L S) (h1 : Surjective L) {m : ℕ} (h2 : Module.finrank ℝ (LinearMap.ker L) = m) : HasInd R β (m + 1) := by
  obtain ⟨S, hS, hr⟩ := hL
  obtain ⟨i, hi⟩ := StrongBundle.exists_isIndexAt (admitsBumpFunctions_rep R) hF.2 hs
  obtain ⟨g1, g2⟩ := p.fredholmIndex_of_mem_linSet hF.2 hi hS
  obtain ⟨κ, -⟩ := hr.exists_kerEquiv
  have h3 := finrank_ker_eq_fredholmIndex_of_surjective g1 (hr.surjective h1)
  have h4 : (m : ℤ) = i := (congrArg (Nat.cast : ℕ → ℤ) (h2.symm.trans κ.finrank_eq)).trans (h3.trans g2)
  have h5 : ((m : ℤ) + 1 - 1) = i := (add_sub_cancel_right _ _).trans h4
  exact ⟨R.S.A.X.PObj.levelVal 1 y, hy, h5 ▸ hi⟩

include hF in
/-- **The parity of the ends of a part.** At a common germ, the operators at `W₂` and at `W₁ ∩ W₂` are onto with kernels of dimension `m`, and `W₁ ∩ W₂` has no free punctures. Then the sum of the parities at the ends of `W₂` is even. -/
theorem wpar_eq_zero_of_common (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {α : Building H 3 (δ.δ 0).δ} {W₁ W₂ : Set α.dom.S} {h₁ : α.data.IsPart W₁ 0 0} {h₂ : α.data.IsPart W₂ 0 0} {hc : α.data.IsPart (W₁ ∩ W₂) 0 0}
    {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {xb : Fin 3 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach} {𝔤 : VarGerm R.S.A x xb G}
    (hg : IsCommonGerm h₁ h₂ hc T Tb 𝔤) (hN : (Building.part hc).data.neg = ∅) (hP : (Building.part hc).data.pos = ∅) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) {Lb : ∀ b, Op R (xb b)} {m : ℕ}
    (hL : ∀ b, ∃ S ∈ (𝔤.pointb hyb b).linSet R.F, Reads (𝔤.pointb hyb b) (Lb b) S) (h3 : ∀ b, Surjective (Lb b)) (h4 : ∀ b, Module.finrank ℝ (LinearMap.ker (Lb b)) = m) (d₂ : Deco bp (Building.part h₂)) (dc : Deco bp (Building.part hc)) :
    Weyl.wpar (Building.ptPar (czParity J) (Building.part h₂)) (d₂.P ++ d₂.N) = 0 := by
  have i2 : HasInd R (Building.part h₂) (m + 1) := hasInd_of_reads (hF := hF) ((class_bld (Tb 1)).trans (buildingClass_eq.2 hg.iso₂).symm) (hyb 1) (hL 1) (h3 1) (h4 1)
  have ic : HasInd R (Building.part hc) (m + 1) := hasInd_of_reads (hF := hF) ((class_bld (Tb 2)).trans (buildingClass_eq.2 hg.isoc).symm) (hyb 2) (hL 2) (h3 2) (h4 2)
  have e1 : dc.P = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => (hP ▸ (dc.memP y).1 hy : y ∈ (∅ : Set _))
  have e2 : dc.N = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => (hN ▸ (dc.memN y).1 hy : y ∈ (∅ : Set _))
  have h5 := hasInd_parity hn hR hF ic dc
  rw [e1, e2] at h5
  exact (hasInd_parity hn hR hF i2 d₂).trans h5.symm

end SFT
