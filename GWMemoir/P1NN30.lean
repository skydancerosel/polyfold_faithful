import GWMemoir.P1NN29

/-!
# Two ghost-bubble charts of one stratum: the representative of the new section over `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the norms of
`H^{3,δ₀}_c(S, u*TQ)` as finite sums of semi-norms) and Lemmas 3.14–3.17 (the transitions between
charts of the same type), for the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The blocks of a section `ζ` of `S² ⊔ S² × ℝ²` that vanishes at height `≤ H(5/2)` on both spheres
are read off from its two neck blocks at `inl e₂` and `inr e₂` (`GWMemoir.p1nn_discOp_rep_side`):

* `p1nnPick c bl br`: `bl` for `c` on the main sphere, `br` on the ghost sphere;
* **`p1nnAsm T bl br`**: the disc block `(i, k)` is `T_i((pick(z_i) bl br)_k)`, the neck block
  `(j, k)` is `(pick(x_j) bl br)_k`; **`p1nn_asm_isScSmooth`**: sc-smooth in `(bl, br)`;
* **`p1nn_asm_rep`**: there are disc operators `T_i` such that `p1nnAsm T bl br` represents every
  such `ζ` whose neck blocks at `inl e₂`, `inr e₂` are `bl`, `br`.

For the new section `η'` of the transition over `a = 0` this assembles the representative
(step (v) of the construction):

* **`p1nn_rest_rep`**: the rest `p1nnRest p1nnChiN η' = p1nnRestN + p1nnGF` is represented by
  `p1nnAsm T bl br + F(v)`, for `bl` the neck block of the rest at `inl e₂`
  (`GWMemoir.p1nn_restNeck_tau_small`), `br = p1nnNPi(p1mcNeck(w, (v_{inr e₂}, 0)))`
  (`GWMemoir.p1nn_ghostNeck_rep`) and `F` the far ghost map (`GWMemoir.p1nn_ghostFar`);
* **`p1nn_new_rep`**: with a representative `W` of `χ η'(inl ·) ⊔ 0`
  (`GWMemoir.p1nn_main_rep_new`), `W + Mt(p1nnAsm T bl br + F(v))` represents `η'`
  (`GWMemoir.p1nn_rep_of_rest`);
* **`p1nn_new_eq`** (step (vi)): when `η' = η_{x'}`, this is the point `x'` itself
  (uniqueness of representatives): the section part of `τ` over `a = 0` is the assembled map.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The assembly from two neck blocks -/

section Asm

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `bl` on the main sphere, `br` on the ghost sphere. -/
def p1nnPick {α : Type} (c : S22) (bl br : α) : α := Sum.elim (fun _ => bl) (fun _ => br) c

@[simp] lemma p1nnPick_inl {α : Type} (z : S2) (bl br : α) :
    p1nnPick (Sum.inl z) bl br = bl := rfl

@[simp] lemma p1nnPick_inr {α : Type} (z : S2) (bl br : α) :
    p1nnPick (Sum.inr z) bl br = br := rfl

variable (A) in
/-- **The blocks assembled from two neck blocks**: `T_i((pick(z_i) bl br)_k)` on the disc
`(i, k)`, `(pick(x_j) bl br)_k` on the neck `(j, k)`. -/
def p1nnAsm (T : Fin A.nd → ScOperator (Neck.scCylC δ h0 hmono) (Neck.scCyl δ h0 hmono))
    (bl br : (p1mcNB δ h0 hmono) 0) : (blocks (p1nsCst E2 A) δ h0 hmono) 0 :=
  (fun ik => T ik.1 0 (p1nnPick (A.center ik.1) bl br ik.2),
    fun jk => p1nnPick (A.node jk.1) bl br jk.2)

/-- **The assembly is sc-smooth** in two sc-smooth neck blocks. -/
theorem p1nn_asm_isScSmooth
    (T : Fin A.nd → ScOperator (Neck.scCylC δ h0 hmono) (Neck.scCyl δ h0 hmono))
    {X : ScBanach} {D : Set (X 0)} (hD : IsScDomain X D) {fl fr : X 0 → (p1mcNB δ h0 hmono) 0}
    (hl : IsScSmooth D fl) (hr : IsScSmooth D fr) :
    IsScSmooth (F := blocks (p1nsCst E2 A) δ h0 hmono) D fun x =>
      p1nnAsm A δ h0 hmono T (fl x) (fr x) := by
  have hpick : ∀ c : S22, IsScSmooth (F := p1mcNB δ h0 hmono) D fun x =>
      p1nnPick c (fl x) (fr x) := fun c => by
    rcases c with z | z
    · exact hl
    · exact hr
  have hproj : ∀ (c : S22) (l : Fin p1mcN), IsScSmooth (F := Neck.scCylC δ h0 hmono) D
      fun x => p1nnPick c (fl x) (fr x) l := fun c l =>
    IsScSmooth.comp hD (isScDomain_univ _)
      ((ntProjOp (fun _ : Fin p1mcN => Neck.scCylC δ h0 hmono) l).isScSmooth
        (isScDomain_univ _)) (hpick c) (mapsTo_univ _ _)
  have hd : IsScSmooth (F := finPiSc fun _ : Fin A.nd × Fin p1mcN => Neck.scCyl δ h0 hmono) D
      fun x => (p1nnAsm A δ h0 hmono T (fl x) (fr x)).1 :=
    p1nn_isScSmooth_finPi hD fun ik => IsScSmooth.comp hD (isScDomain_univ _)
      ((T ik.1).isScSmooth (isScDomain_univ _)) (hproj (A.center ik.1) ik.2) (mapsTo_univ _ _)
  have hn : IsScSmooth (F := finPiSc fun _ : Fin A.nn × Fin p1mcN => Neck.scCylC δ h0 hmono) D
      fun x => (p1nnAsm A δ h0 hmono T (fl x) (fr x)).2 :=
    p1nn_isScSmooth_finPi hD fun jk => hproj (A.node jk.1) jk.2
  exact hd.scPair hD hn

variable (hA : IsStdNeck A) (hG : GlueCharts A)

/-- The hypothesis that `b` is the neck block of `ζ` at every neck at `ι_side e₂`. -/
def P1NNNeckBl (ζ : Section E2 twoSpheres) (side : Bool) (b : (p1mcNB δ h0 hmono) 0) : Prop :=
  ∀ j, A.node j = t4kkι side (pt 2) → ∀ k : Fin p1mcN,
    (b k).1 = neckConst (p1nsCst E2 A) j k ζ ∧
      (H.val (b k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep (p1nsCst E2 A) j k ζ

include hA hG in
/-- **The assembled blocks represent `ζ`**: there are disc operators `T_i` such that
`p1nnAsm T bl br` represents every `ζ` vanishing at height `≤ H(5/2)` on both spheres whose neck
blocks at `inl e₂` and `inr e₂` are `bl` and `br`. -/
theorem p1nn_asm_rep (hs : ∀ j, A.s0 j = 1) :
    ∃ T : Fin A.nd → ScOperator (Neck.scCylC δ h0 hmono) (Neck.scCyl δ h0 hmono),
      ∀ (ζ : Section E2 twoSpheres),
        (∀ b y, p1nsHt y ≤ p1nnHs (5 / 2) → ζ (t4kkι b y) = 0) →
        ∀ bl br : (p1mcNB δ h0 hmono) 0,
          P1NNNeckBl (A := A) δ h0 hmono ζ true bl → P1NNNeckBl (A := A) δ h0 hmono ζ false br →
          IsRep (A := p1nsCst E2 A) ζ (p1nnAsm A δ h0 hmono T bl br) := by
  have key : ∀ i : Fin A.nd,
      ∃ T : ScOperator (Neck.scCylC δ h0 hmono) (Neck.scCyl δ h0 hmono),
        ∀ (ζ : Section E2 twoSpheres),
          (∀ b y, p1nsHt y ≤ p1nnHs (5 / 2) → ζ (t4kkι b y) = 0) →
          ∀ bl br : (p1mcNB δ h0 hmono) 0,
            P1NNNeckBl (A := A) δ h0 hmono ζ true bl →
            P1NNNeckBl (A := A) δ h0 hmono ζ false br → ∀ k : Fin p1mcN,
              (H.val (T 0 (p1nnPick (A.center i) bl br k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
                discRep (p1nsCst E2 A) i k ζ := by
    intro i
    obtain ⟨b, z, hz⟩ := t4kk_exists_side (A.center i)
    obtain ⟨j, hj⟩ : ∃ j, A.node j = t4kkι b (pt 2) := by
      cases b
      · exact A.exists_node_inr
      · exact A.exists_node_inl
    obtain ⟨T, hT⟩ := p1nn_discOp_rep_side hA hG δ h0 hmono b hs hj i hz
    refine ⟨T, fun ζ hζ bl br hl hr k => ?_⟩
    cases b
    · have e : p1nnPick (A.center i) bl br = br := by rw [hz]; rfl
      rw [e]
      obtain ⟨h1, h2⟩ := hr j hj k
      exact hT ζ (hζ false) _ k h1 h2
    · have e : p1nnPick (A.center i) bl br = bl := by rw [hz]; rfl
      rw [e]
      obtain ⟨h1, h2⟩ := hl j hj k
      exact hT ζ (hζ true) _ k h1 h2
  choose T hT using key
  refine ⟨T, fun ζ hζ bl br hl hr => ⟨fun i k => hT i ζ hζ bl br hl hr k, fun j k => ?_⟩⟩
  rcases p1ns_node_cases j with h | h
  · have e : p1nnPick (A.node j) bl br = bl := by rw [h]; rfl
    change ((p1nnPick (A.node j) bl br) k).1 = _ ∧
      (H.val ((p1nnPick (A.node j) bl br) k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [e]
    exact hl j h k
  · have e : p1nnPick (A.node j) bl br = br := by rw [h]; rfl
    change ((p1nnPick (A.node j) bl br) k).1 = _ ∧
      (H.val ((p1nnPick (A.node j) bl br) k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [e]
    exact hr j h k

end Asm

/-! ## 2. The representative of the rest -/

section Rest

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hA in
/-- **The near rest vanishes at height `≤ H(5/2)` on both spheres.** -/
lemma p1nn_restN_low' (η : Section E2 twoSpheres) :
    ∀ b y, p1nsHt y ≤ p1nnHs (5 / 2) → p1nnRestN p1nnChiN η (t4kkι b y) = 0 :=
  fun b _ hy => p1nn_restN_low b η hy

include hA in
/-- **The neck block of the rest at `inl e₂` is that of the near rest.** -/
lemma p1nn_neckBl_restN_inl {η : Section E2 twoSpheres} {bl : (p1mcNB δ h0 hmono) 0}
    (hl : ∀ j, A.node j = Sum.inl (pt 2) → ∀ k : Fin p1mcN,
      (bl k).1 = neckConst (p1nsCst E2 A) j k (p1nnRest p1nnChiN η) ∧
        (H.val (bl k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep (p1nsCst E2 A) j k (p1nnRest p1nnChiN η)) :
    P1NNNeckBl (A := A) δ h0 hmono (p1nnRestN p1nnChiN η) true bl := by
  intro j hj k
  obtain ⟨h1, h2⟩ := hl j hj k
  obtain ⟨e1, e2⟩ := p1nn_restN_neck_inl hA p1nnChiN η hj k
  exact ⟨h1.trans e1.symm, h2.trans (by rw [e2])⟩

include hA in
/-- **The neck block of the near rest at `inr e₂`** from `GWMemoir.p1nn_ghostNeck_rep`. -/
lemma p1nn_neckBl_restN_inr (hs : ∀ j, A.s0 j = 1) {d : ℕ} {G : (Fin d → ℝ) × E2 → E2}
    (hGs : ContDiff ℝ ∞ G) (w : Fin d → ℝ) {η η' : Section E2 twoSpheres}
    (hη' : ∀ y, η' (Sum.inr y) = G (w, η (Sum.inr y)))
    {v : (blocks (p1NAtlas A hA) δ h0 hmono) 0} (hv : IsRep (A := p1NAtlas A hA) η v)
    {jr : Fin A.nn} (hjr : A.node jr = Sum.inr (pt 2)) :
    P1NNNeckBl (A := A) δ h0 hmono (p1nnRestN p1nnChiN η') false
      (p1nnNPi δ h0 hmono 0 (p1mcNeck hGs δ h0 hmono (w, (p1nnOldB δ h0 hmono jr v, 0)))) := by
  intro j hj k
  have hb : ∀ l, (p1nnOldB δ h0 hmono jr v l).1 = neckConst (p1NAtlas A hA) j l η ∧
      (H.val (p1nnOldB δ h0 hmono jr v l).2 : ℝ × ℝ → ℝ) =ᵐ[cyl]
        neckRep (p1NAtlas A hA) j l η := by
    intro l
    obtain ⟨h1, h2⟩ := p1nn_oldB_rep δ h0 hmono hv jr l
    have hc : neckConst (p1NAtlas A hA) jr l η = neckConst (p1NAtlas A hA) j l η := by
      change crd l (η (A.node jr)) = crd l (η (A.node j))
      rw [hjr, hj]; rfl
    have hr : neckRep (p1NAtlas A hA) jr l η = neckRep (p1NAtlas A hA) j l η := funext fun p => by
      rw [p1nn_neckRep_ghost hA hs hjr, p1nn_neckRep_ghost hA hs hj]
    exact ⟨h1.trans hc, h2.trans (by rw [hr])⟩
  exact p1nn_ghostNeck_rep hA δ h0 hmono hGs hs hj w hη' _ hb k

include hA hG in
/-- **The representative of the rest** `p1nnRest p1nnChiN η'`: for the disc operators of
`p1nn_asm_rep`, a neck block `bl` of the rest at `inl e₂`, the ghost neck block
`br = p1nnNPi(p1mcNeck(w, (v_{inr e₂}, 0)))` of a representative `v` of `η`, and a far ghost
representative `f` of `p1nnGF p1nnChiN η'`, `p1nnAsm T bl br + f` represents the rest whenever
`η' = G(w, η)` on the ghost sphere. -/
theorem p1nn_rest_rep (hs : ∀ j, A.s0 j = 1)
    (T : Fin A.nd → ScOperator (Neck.scCylC δ h0 hmono) (Neck.scCyl δ h0 hmono))
    (hT : ∀ (ζ : Section E2 twoSpheres),
        (∀ b y, p1nsHt y ≤ p1nnHs (5 / 2) → ζ (t4kkι b y) = 0) →
        ∀ bl br : (p1mcNB δ h0 hmono) 0,
          P1NNNeckBl (A := A) δ h0 hmono ζ true bl → P1NNNeckBl (A := A) δ h0 hmono ζ false br →
          IsRep (A := p1nsCst E2 A) ζ (p1nnAsm A δ h0 hmono T bl br))
    {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} (hGs : ContDiff ℝ ∞ G) (w : Fin d → ℝ)
    {η η' : Section E2 twoSpheres} (hη' : ∀ y, η' (Sum.inr y) = G (w, η (Sum.inr y)))
    {v : (blocks (p1NAtlas A hA) δ h0 hmono) 0} (hv : IsRep (A := p1NAtlas A hA) η v)
    {jr : Fin A.nn} (hjr : A.node jr = Sum.inr (pt 2)) {bl : (p1mcNB δ h0 hmono) 0}
    (hl : ∀ j, A.node j = Sum.inl (pt 2) → ∀ k : Fin p1mcN,
      (bl k).1 = neckConst (p1nsCst E2 A) j k (p1nnRest p1nnChiN η') ∧
        (H.val (bl k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep (p1nsCst E2 A) j k (p1nnRest p1nnChiN η'))
    {f : (blocks (p1nsCst E2 A) δ h0 hmono) 0}
    (hf : IsRep (A := p1nsCst E2 A) (p1nnGF p1nnChiN η') f) :
    IsRep (A := p1nsCst E2 A) (p1nnRest p1nnChiN η')
      (p1nnAsm A δ h0 hmono T bl
        (p1nnNPi δ h0 hmono 0 (p1mcNeck hGs δ h0 hmono (w, (p1nnOldB δ h0 hmono jr v, 0)))) +
        f) := by
  have h1 := hT (p1nnRestN p1nnChiN η') (p1nn_restN_low' hA η') bl _
    (p1nn_neckBl_restN_inl hA δ h0 hmono hl)
    (p1nn_neckBl_restN_inr hA δ h0 hmono hs hGs w hη' hv hjr)
  rw [p1nn_rest_split]
  exact h1.add hf

include hA in
/-- **The representative of the new section** (step (v)): with `W` representing
`χ η'(inl ·) ⊔ 0` in `p1NAtlas` (`GWMemoir.p1nn_main_rep_new`, `χ = p1nnChiN`) and `w`
representing the rest in the constant atlas, `W + Mt(w)` represents `η'`. -/
theorem p1nn_new_rep (hs : ∀ j, A.s0 j = 1) {η' : Section E2 twoSpheres}
    {W : (blocks (p1NAtlas A hA) δ h0 hmono) 0} {w : (blocks (p1nsCst E2 A) δ h0 hmono) 0}
    (hW : IsRep (A := p1NAtlas A hA) (p1nseF0 (fun y => p1nnChiN y • η' (Sum.inl y))) W)
    (hw : IsRep (A := p1nsCst E2 A) (p1nnRest p1nnChiN η') w) :
    IsRep (A := p1NAtlas A hA) η' (W + p1nseMt hA δ h0 hmono contMDiff_p1nnTh p1nnTh_zero 0 w) :=
  p1nn_rep_of_rest hA δ h0 hmono hs (p1nn_chiN_spec hA hs).2.1 hW hw

variable (hD : P1NDense hA δ h0 hmono)

include hA in
/-- **The new section's point is the assembled representative** (step (vi)): if `η' = η_{x'}`
then `W + Mt(w) = x'`, by the uniqueness of representatives. -/
theorem p1nn_new_eq (hs : ∀ j, A.s0 j = 1) (x' : (p1NEuSc hA δ h0 hmono hD) 0)
    {W : (blocks (p1NAtlas A hA) δ h0 hmono) 0} {w : (blocks (p1nsCst E2 A) δ h0 hmono) 0}
    (hW : IsRep (A := p1NAtlas A hA)
      (p1nseF0 (fun y => p1nnChiN y • p1NEta hA δ h0 hmono hD x' (Sum.inl y))) W)
    (hw : IsRep (A := p1nsCst E2 A) (p1nnRest p1nnChiN (p1NEta hA δ h0 hmono hD x')) w) :
    W + p1nseMt hA δ h0 hmono contMDiff_p1nnTh p1nnTh_zero 0 w = x'.1 := by
  have h1 := p1nn_new_rep hA δ h0 hmono hs hW hw
  have h2 : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1NEta hA δ h0 hmono hD x') x'.1 := (p1NEta_spec hA δ h0 hmono hD x').2.2.1
  exact Prod.ext (funext fun ik => H_ext_ae ((h1.1 ik.1 ik.2).trans (h2.1 ik.1 ik.2).symm))
    (funext fun jk => Prod.ext ((h1.2 jk.1 jk.2).1.trans (h2.2 jk.1 jk.2).1.symm)
      (H_ext_ae (((h1.2 jk.1 jk.2).2).trans ((h2.2 jk.1 jk.2).2).symm)))

end Rest

end GWMemoir
