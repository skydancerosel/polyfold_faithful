import GWMemoir.P1Hk4
import GWMemoir.P1NN103

/-!
# The transitions between two charts at twisted nodal centres at the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 and
Theorem 3.13: two good uniformizing families at maps with one node are compatible near every pair
of points with `a = 0` and isomorphic objects.  The twists, the labels, the radii and the atlases of
the two charts are arbitrary.

* `P1hkNeck r`: for `‖x‖ < r` the reading of `η_x` at the node is at most `1/4`; this is a bound
  of the radius which does not depend on the twist, `p1hk5_exists_neck`;
* `p1hk5_iso_zero`: an isomorphism of nodal objects gives Möbius maps `e`, `f` of the two spheres
  with `e(e₀) = e₀`, `e(e₂) = e₂`, `f(e_i) = e_i`, and the labels are equal;
* `p1hk5_isoLift`: the sc-smooth lift of the isomorphisms;
* **`p1hk5_locAt`**: the local comparison at the points over `a = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The radius at the neck -/

section Neck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The radius at the neck**: for `‖x‖ < r` the reading of `η_x` at the node is at most `1/4`. -/
def P1hkNeck (r : ℝ) : Prop := ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
  ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (p1NEta hA δ h0 hmono hD x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4

variable {hA δ h0 hmono hD}

lemma P1hkNeck.mono {r r' : ℝ} (h : P1hkNeck hA δ h0 hmono hD r) (hr : r' ≤ r) :
    P1hkNeck hA δ h0 hmono hD r' := fun x hx => h x (hx.trans_le hr)

variable (hA δ h0 hmono hD)

/-- The condition holds for all small radii. -/
theorem p1hk5_exists_neck (hs0 : ∀ j, 1 ≤ A.s0 j) : ∃ r > 0, P1hkNeck hA δ h0 hmono hD r :=
  p1ng1_exists_neck hA δ h0 hmono hD hs0

end Neck

/-! ## 2. The comparison at the nodal points -/

section Pair

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA δ h0 hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A}
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB δ h0 hmono} {hGC : GlueCharts B} {hσD : P1NSigDisc B}
  {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {D D' : P1hfDat}

/-- **An isomorphism of nodal objects** of two charts: the labels agree, and the maps differ by a
Möbius map `e` of the main sphere with `e(e₀) = e₀`, `e(e₂) = e₂`. -/
theorem p1hk5_iso_zero (h : P1hfOK hA δ h0 hmono hD D) (h' : P1hfOK hB δ h0 hmono hDB D')
    (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) (x' : p1hfO hB δ h0 hmono hDB hGC hσD hδ0 hβ D')
    (hx : x.1.1 = 0) (hi : Nonempty ((p1hfObj h x).Iso (p1hfObj h' x'))) :
    x'.1.1 = 0 ∧ D.lab = D'.lab ∧ ∃ e f : p1Conf3, p1Mob e (pt 0) = pt 0 ∧
      p1Mob e (pt 2) = pt 2 ∧ p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1 ∧
      p1Mob f (pt 2) = pt 2 ∧
      (∀ y, p1hfMap0 D'.A (p1NEta hB δ h0 hmono hDB x'.1.2) (Sum.inl y) =
        p1hfMap0 D.A (p1NEta hA δ h0 hmono hD x.1.2) (Sum.inl (p1Mob e y))) ∧
      ∀ y, p1hfMap0 D'.A (p1NEta hB δ h0 hmono hDB x'.1.2) (Sum.inr y) =
        p1hfMap0 D.A (p1NEta hA δ h0 hmono hD x.1.2) (Sum.inr (p1Mob f y)) := by
  obtain ⟨g⟩ := hi
  obtain ⟨k1, e, f, e2, f2, e0, hl, r1, r2⟩ :=
    p1hk4_rel_of_iso (p1ncLN_surj D'.lab) (p1hk4_nf_N h x) (p1hk4_nf_N h' x') hx g
  obtain ⟨l1, l2, l3⟩ := p1hk4_lab hl
  exact ⟨k1, l1, e, f, e0, e2, l2, l3, f2, r1, r2⟩

/-- **The lift of the isomorphisms near a nodal point.** -/
theorem p1hk5_isoLift (hs1 : ∀ j, A.s0 j = 1) (hsB : ∀ j, B.s0 j = 1)
    (hδ : ∀ m, δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw)
    (h : P1hfOK hA δ h0 hmono hD D) (h' : P1hfOK hB δ h0 hmono hDB D')
    (hN : P1hkNeck hA δ h0 hmono hD D.r) (hN' : P1hkNeck hB δ h0 hmono hDB D'.r)
    (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) (x' : p1hfO hB δ h0 hmono hDB hGC hσD hδ0 hβ D')
    (hx : x.1.1 = 0) (hi : Nonempty ((p1hfObj h x).Iso (p1hfObj h' x'))) :
    ∃ (V : Set (((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0))
      (F : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 →
        ((ScBanach.const ℂ).prod (p1NEuSc hB δ h0 hmono hDB)) 0),
      IsOpen V ∧ x.1 ∈ V ∧ IsScSmooth V F ∧ F x.1 = x'.1 ∧
      (∀ y ∈ V, y ∈ p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D →
        F y ∈ p1hfO hB δ h0 hmono hDB hGC hσD hδ0 hβ D') ∧
      ∀ (y : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D)
        (y' : p1hfO hB δ h0 hmono hDB hGC hσD hδ0 hβ D'), y.1 ∈ V → y'.1 = F y.1 →
        Nonempty ((p1hfObj h y).Iso (p1hfObj h' y')) := by
  obtain ⟨hx', hlab, e, f, e0, e2, f0, f1, f2, r1, r2⟩ := p1hk5_iso_zero h h' x x' hx hi
  set EA := p1NEuSc hA δ h0 hmono hD
  set EB := p1NEuSc hB δ h0 hmono hDB
  set S : ScBanach := (ScBanach.const ℂ).prod EA with hS
  set U : Set (S 0) := {y | ‖y.2‖ < D.r} with hU
  have hUo : IsOpen U := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hUd := p1nsi_isScDomain hUo
  have hn : ‖x'.1.2‖ < D'.r := p1hf_norm_lt x'
  obtain ⟨V, a', X, DD, CC, hVU, L, hV⟩ := p1hk3_lift hA hD hG hs1 hB hDB hGC hσD hsB hδ0 hδ hW hβ
    D.A D'.A (S := S) (U := U) hUo (s₀ := x.1) (p1hf_norm_lt x) (a := fun y => y.1)
    ((ScBanach.prodFstOp (ScBanach.const ℂ) EA).isScSmooth hUd) (x := fun y => y.2)
    ((ScBanach.prodSndOp (ScBanach.const ℂ) EA).isScSmooth hUd) hx (fun s hs => hN _ hs)
    e0 e2 f2 (Or.inl ⟨f0, f1⟩) r1 r2 (h'.nondeg hGC hsB hn)
    (N₂ := {y | ‖y‖ < D'.r}) (isOpen_lt continuous_norm continuous_const)
    (fun y hy => (hN' y hy).imp fun _ k => k.1) hn D'.spos
  have hF : IsScSmooth (F := (ScBanach.const ℂ).prod EB) V (scPair a' X) :=
    IsScSmooth.scPair (p1nsi_isScDomain L.isOpen) L.fst_smooth L.snd_smooth
  refine ⟨V, _, L.isOpen, L.mem, hF, Prod.ext (L.fst_base.trans hx'.symm) L.snd_base,
    fun y hy _ => ?_, fun y y' hy hy' => ?_⟩
  · obtain ⟨m1, m2, m3, m4⟩ := hV y hy
    exact ⟨(mem_p1NO hB δ h0 hmono hDB hGC hσD hδ0 hβ).2 ⟨m3, m4, m1⟩, m2⟩
  · have n1 := p1hk4_nf_N h y
    have n2 := p1hk4_nf_N h' y'
    rw [← hlab, hy'] at n2
    refine p1hk4_iso_of_rel (f := p1Std) (DB := DD y.1) (DC := CC y.1) n1 n2 (L.zero _ hy)
      (fun i => ?_) (L.D0 _ hy) ?_ ?_ (fun ha => L.rel_zero _ hy ha) fun ha => L.rel_ne _ hy ha
    · by_cases hi : p1ncLN D.lab i = 2
      · exact Or.inl ⟨hi, hi⟩
      · exact Or.inr ⟨hi, hi, p1Mob_std _⟩
    · rw [L.C0 _ hy, f0, p1Mob_std]
    · rw [L.C1 _ hy, f1, p1Mob_std]

/-- **Two charts at twisted nodal centres are locally comparable at the nodal points.** -/
theorem p1hk5_locAt (hs1 : ∀ j, A.s0 j = 1) (hsB : ∀ j, B.s0 j = 1)
    (hδ : ∀ m, δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw)
    (h : P1hfOK hA δ h0 hmono hD D) (h' : P1hfOK hB δ h0 hmono hDB D')
    (hN : P1hkNeck hA δ h0 hmono hD D.r) (hN' : P1hkNeck hB δ h0 hmono hDB D'.r)
    (q : (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h hs1).O)
    (q' : (p1hfUnif hB δ h0 hmono hDB hGC hσD hδ0 hβ h' hsB).O) (hq : q.down.1.1 = 0)
    (hi : Nonempty (StableMap.Iso ((p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h hs1).obj q).1
      ((p1hfUnif hB δ h0 hmono hDB hGC hσD hδ0 hβ h' hsB).obj q').1)) :
    P1zfLocAt (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h hs1).P
      (fun q => ((p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h hs1).obj q).1)
      (p1hfUnif hB δ h0 hmono hDB hGC hσD hδ0 hβ h' hsB).P
      (fun q => ((p1hfUnif hB δ h0 hmono hDB hGC hσD hδ0 hβ h' hsB).obj q).1) q q' := by
  have hq' := (p1hk5_iso_zero h h' q.down q'.down hq hi).1
  have hi' : Nonempty ((p1hfObj h' q'.down).Iso (p1hfObj h q.down)) := hi.map fun f => f.symm
  obtain ⟨V, F, k1, k2, k3, k4, k5, k6⟩ :=
    p1hk5_isoLift hs1 hsB hδ hW h h' hN hN' q.down q'.down hq hi
  obtain ⟨V', G, m1, m2, m3, m4, m5, m6⟩ :=
    p1hk5_isoLift hsB hs1 hδ hW h' h hN' hN q'.down q.down hq' hi'
  exact p1hk4_locAt (p1hf_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ D) _
    (p1hf_isScRetract hB δ h0 hmono hDB hGC hσD hδ0 hβ D') _
    (ob₁ := fun q => p1hfObj h q.down) (ob₂ := fun q => p1hfObj h' q.down) univ_prod_univ
    univ_prod_univ
    (fun x x' hx => ULift.ext _ _ ((p1hf_iso_iff hA δ h0 hmono hD hG hσ hδ0 hβ h hs1 _ _).1 hx))
    (fun x x' hx => ULift.ext _ _ ((p1hf_iso_iff hB δ h0 hmono hDB hGC hσD hδ0 hβ h' hsB _ _).1 hx))
    k1 k2 k3 k4 k5 (fun x x' hx hx' => k6 x.down x'.down hx hx') m1 m2 m3 m5
    fun x x' hx hx' => m6 x.down x'.down hx hx'

end Pair

end GWMemoir
