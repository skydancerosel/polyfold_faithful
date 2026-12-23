import GWMemoir.P1Kt11
import GWMemoir.P1Kt5

/-!
# The levels of the fibres over the gluing parameter `0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8), for genus `0`,
three marked points, `Q = ℙ¹ = S²` and the class `[ℙ¹]`.

* `P1ktWp A r δ m x`: over the point `x` of a bundle chart with forms `A`: a vector `k` of the fibre which
  represents a form `ζ` of class `(2, d)` lies in `Y_{m,r}` if and only if `ζ` is of class `(2 + r, δ)`;
* `p1kt_tree_level`: the statement for the blocks on a tree of spheres;
* **`p1kt_w_sm`**, **`p1kt_w_N`**, **`p1kt_w_T`**, **`p1kt_w_C`**: `P1ktWp` for the charts of the four
  kinds at the points of level `m` with gluing parameter `0`, `r ≤ m + 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The statement at one point of a chart -/

/-- **The level of the vectors over `x` and the class of the forms.** -/
def P1ktWp {d : ℝ} (A : P1zbB d) (r : ℕ) (δ : ℝ) (m : ℕ) (x : A.O) : Prop :=
  ∀ k, A.p k = x → ∀ ζ, P1WiClass (A.ob (A.p k)).dom (A.ob (A.p k)).u d ζ → A.Rep k ζ →
    (k ∈ A.B.doubleLevel m r ↔ P1ktForm (2 + r) (A.ob (A.p k)).dom (A.ob (A.p k)).u δ ζ)

/-- **The passage to a comparable chart.** -/
theorem p1kt_wp_loc {d : ℝ} {A B : P1zbB d} {x : A.O} {y : B.O} (h : P1zbLocAt A B x y) {r m : ℕ}
    (hr : r ≤ m + 1) {δ : ℝ} (H : P1ktWp B r δ m y) : P1ktWp A r δ m x := by
  obtain ⟨V, V', τ, Θ, hx, hxy, hl, hi, -, hR⟩ := h
  rintro k rfl ζ hζ hk
  have hc : B.p (Θ k) = y := (hl.covers k hx).trans hxy
  obtain ⟨f⟩ : Nonempty ((A.ob (A.p k)).Iso (B.ob (B.p (Θ k)))) := by
    rw [hl.covers k hx]; exact hi _ hx
  have h1 := p1kt_form_iso le_rfl (δ := d) f (ζ := ζ)
  have h2 := p1kt_form_iso (r := 2 + r) (by omega) (δ := δ) f (ζ := ζ)
  refine (p1kt_iso_dl hl hr hx).trans ((H (Θ k) hc _ ?_ ((hR k hx f).1 ζ hk)).trans h2)
  exact p1kt_form_two.1 (h1.2 (p1kt_form_two.2 hζ))

/-! ## 2. The double filtration of the bundles over the charts -/

section Bg

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O)
  {Φ : P1FibFam V} (D : P1BgBase O Φ)

/-- The bundle `{(x, ξ) : x ∈ O, P_{x₁} ξ = ξ}`. -/
theorem p1kt_bg_dl {m k : ℕ} (hk : k ≤ m + 1) (y : P1bgY (O := O) Φ)
    (hy : p1bgP (O := O) Φ y ∈ (saUPolyR hO o₀).levelSet m) :
    y ∈ (p1bgBundle hO o₀ D).doubleLevel m k ↔ y.down.1.2 ∈ range (Φ.X.toBase k) := by
  refine ((p1bgBundle hO o₀ D).mem_doubleLevel_iff (c := p1bgChart hO o₀ D) (mem_singleton _)
    (mem_univ _) hk).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact (p1kt_level_retract hO o₀ m _).1 hy

end Bg

/-- The trivial bundle over a chart at a smooth centre. -/
theorem p1kt_sm_dl (C : P1ggCentre) (F : ScBanach) {R : ℝ} (hR : 0 < R) {m k : ℕ} (hk : k ≤ m + 1)
    (y : p1olbK C.W F R) (hy : p1olbP C.W F R y ∈ (p1ggcPoly C.W hR).levelSet m) :
    y ∈ (p1olbB C.W F hR).doubleLevel m k ↔ p1olbCo y ∈ range (F.toBase k) := by
  have hO : IsRelOpenInQuadrant (p1olbPs0 C hR).model.E (p1olbPs0 C hR).model.C
      (p1olbPs0 C hR).model.O := relOpen_of_isOpen (E := C.W) isOpen_ball
  have h1 : y ∈ (p1olbCh F (p1olbPs0_isChart C hR) hO).toPartialEquiv.source := by
    rw [(p1olbCh F (p1olbPs0_isChart C hR) hO).source_eq]; exact mem_univ _
  refine ((p1olbB C.W F hR).mem_doubleLevel_iff
    (c := p1olbCh F (p1olbPs0_isChart C hR) hO)
    ⟨p1olbChD C.W F (p1olbPs0 C hR) (p1olbPs0_isChart C hR) hO, _, mem_singleton _, rfl⟩ h1 hk).trans
      ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact ((p1ggcPoly C.W hR).mem_levelSet_iff (p1olbPs0_isChart C hR) (mem_univ _)).1 hy

/-! ## 3. A tree of spheres -/

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- The levels of the fibre at `c.fold`. -/
lemma p1kt_ntFib_iff (k : ℕ) (v : (ntFib C) 0) : v ∈ range ((ntFib C).toBase k) ↔
    v.1 ∈ range ((fibreBlocks C.ntAtlas C.δ C.h0 C.hmono).toBase k) :=
  mem_range_toBase_ofSubspace _ _ k v

/-- **The levels of the blocks over `a = 0`**: let the twisted map `κ · exp_c(η)` be of class
`K ≥ 2 + k`.  A tuple of blocks which represents the untwisted form `𝓛⁻¹ (dκ)⁻¹ ζ` is on level `k` if and
only if `ζ` is of class `(2 + k, δ_k)`. -/
theorem p1kt_tree_level (hL : C.L = p1NLoc) (K : ℕ) [Fact (3 ≤ K)] (k : ℕ) [P1ktKr K (2 + k)]
    (η : Section E2 T.X) (hU : ∀ z, IsUnit (C.L.transport jStd (c.fold z) (η z)))
    {κ : T.X.S → p1Conf3} (hκ : P1htAdm (X := T.X) (NTSph.comp T.k) κ)
    (hB : P1ktwBase (X := T.X) K (NTSph.comp T.k) fun y => p1Mob (κ y) (ntExp c C.L η y))
    {L : Type*} (rd : L → (ntFib C) 0) :
    P1ktW (C.δ 0) (2 + k) (C.δ k) T.X (fun y => p1Mob (κ y) (ntExp c C.L η y))
      (fun v => rd v ∈ range ((ntFib C).toBase k)) fun v ζ =>
        (fun v (ζ : Form E2 T.X) => (∀ y, ζ y ∈ T.X.antiLinearForms jStd (ntExp c C.L η y) y) ∧
          IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
            (fun y => (Ring.inverse (C.L.transport jStd (c.fold y) (η y))).comp (ζ y)) (rd v).1)
          v fun y => (p1htDi κ (ntExp c C.L η) y).comp (ζ y) := by
  have hC := p1wiComps_comp T.k
  have hJ : ∀ w z, T.X.j.J (NTSph.comp T.k w z) = jStdMap z := NTSph.ntJ_comp T.k
  have hE : P1ktwBase (X := T.X) K (NTSph.comp T.k) (ntExp c C.L η) := p1kt_untw hC hκ hB
  have hF : P1ktwBase (X := T.X) K (NTSph.comp T.k) c.fold :=
    p1ktw_base_smooth c.contMDiff_fold.continuous fun w =>
      c.contMDiff_fold.comp (NTSph.contMDiff_comp T.k w)
  have hex : ∀ y, p1NLoc.ex ⟨c.fold y, η y⟩ = ntExp c C.L η y := fun y => by
    change _ = C.L.ex ⟨c.fold y, η y⟩; rw [hL]
  have h1 : P1ktwTrs (X := T.X) K (NTSph.comp T.k) c.fold (ntExp c C.L η)
      fun y => C.L.transport jStd (c.fold y) (η y) := by
    have h2 := p1ktw_trs_N hF hE η fun y => (hex y).symm
    rw [hL] at h2 ⊢; exact h2
  have h3 : P1WiTrs (X := T.X) (NTSph.comp T.k) c.fold (ntExp c C.L η)
      fun y => C.L.transport jStd (c.fold y) (η y) := by
    have h2 := p1wi_trs_N hF.three hE.three η fun y => (hex y).symm
    rw [hL] at h2 ⊢; exact h2
  refine p1kt_act_level (r := 2 + k) hC hJ hκ hE C.h0 (Neck.δ_nonneg C.δ C.h0 C.hmono k)
    (Lv := fun v => rd v ∈ range ((ntFib C).toBase k))
    (Rep := fun v (ζ : Form E2 T.X) =>
      (∀ y, ζ y ∈ T.X.antiLinearForms jStd (ntExp c C.L η y) y) ∧
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (fun y => (Ring.inverse (C.L.transport jStd (c.fold y) (η y))).comp (ζ y)) (rd v).1)
    fun v ζ hζ hr => ?_
  exact (p1kt_ntFib_iff C k (rd v)).trans (p1kt_val_level hC hJ hF hE (p1wi_atl_tree C)
    (fun z => Ring.mul_inverse_cancel _ (hU z)) (fun z => Ring.inverse_mul_cancel _ (hU z))
    (fun z => C.L.transport_comp_J jStd (c.fold z) (η z)) h1 h3 (rd v).1 hζ hr.2)

/-- The class of the calculus on the nodal sphere. -/
lemma p1kt_base_two {K : ℕ} [Fact (3 ≤ K)] {d : ℝ} (hd : 0 ≤ d) {u : S22 → S2}
    (h : P1jcReg twoSpheres K d u) :
    P1ktwBase (X := sphTree2.X) K (NTSph.comp sphTree2.k) u := by
  have hn : ∀ x : S22, x ∈ sphTree2.X.nodalPts ↔ x ∈ twoSpheres.nodalPts := fun x => by
    rw [p1nb_nodalPts]; exact Iff.rfl
  refine p1ktw_base_of (X := sphTree2.X) (p1wiComps_comp sphTree2.k) (NTSph.ntJ_comp sphTree2.k)
    h.continuous hd (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨q, hq, hx'⟩ := (hn x).1 hx
    exact h.nodal q hq x hx'
  · exact h.regular x fun q hq hx' => hx ((hn x).2 ⟨q, hq, hx'⟩)

end Tree

/-- The classes of the memoir: `K = 3 + m`, `r = 2 + k`, `k ≤ m + 1`. -/
lemma p1kt_kr {m k : ℕ} (hk : k ≤ m + 1) : P1ktKr (3 + m) (2 + k) := ⟨by omega, by omega⟩

/-! ## 4. The charts at smooth centres -/

section Sm

/-- **The charts at smooth centres**: at every point of level `m`. -/
theorem p1kt_w_sm (K : P1hsCen) {R : ℝ} (hR : 0 < R) {d : ℝ} {m k : ℕ} (hk : k ≤ m + 1)
    (x : p1ggcO K.C.W R) (hx : x ∈ (p1ggcPoly K.C.W hR).levelSet m) :
    P1ktWp (p1hsB K hR d) k (K.C.δ k) m x := by
  rintro y rfl ζ hζ hy
  refine (p1kt_sm_dl K.C (p1olbFb K.C) hR hk y hx).trans ?_
  have : Fact (3 ≤ 3 + m) := ⟨Nat.le_add_right 3 m⟩
  have := p1kt_kr hk
  set z : K.C.W 0 := (p1olbP K.C.W (p1olbFb K.C) R y).down.1
  set α := p1hsStable K d z
  set η := p1g20Sec K.C z
  have hC : P1WiComps (fun _ : Unit => (id : S2 → S2)) := p1wiComps_id
  have hJ : ∀ (w : Unit) (y : S2), sphere3.j.J y = jStdMap y := fun _ _ => rfl
  have hB : P1ktwBase (X := sphere3) (3 + m) (fun _ : Unit => (id : S2 → S2)) α.u :=
    p1kt_base_of_reg hC hJ (Neck.δ_nonneg K.C.δ K.C.h0 K.C.hmono m)
      ((p1kt_sm_level K.C hR m _).1 hx)
  have hB₀ : P1ktwBase (X := sphere3) (3 + m) (fun _ : Unit => (id : S2 → S2)) K.C.u :=
    p1ktw_base_smooth K.C.hu.continuous fun _ => K.C.hu
  have hex : ∀ y : S2, α.u y = ncM_localAddition.ex ⟨K.C.u y, η y⟩ := fun y => rfl
  have hid : ∀ ζ : Form E2 α.dom, (NodalSurface.Iso.refl α.dom).symm.pullbackForm ζ = ζ :=
    fun ζ => NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
  obtain ⟨φ, η', hc, hr, he, ha, hw⟩ := hy
  obtain rfl : φ = NodalSurface.Iso.refl α.dom := p1wi_iso_sphere (X := α.dom) _ _
  obtain rfl : η' = η := p1olb_rep_eq K.C hc hr (p1g20Sec_spec K.C z).1 (p1g20Sec_spec K.C z).2
  refine (mem_range_toBase_ofSubspace _ _ k (p1olbCo y)).trans ?_
  exact p1kt_val_level (X := sphere3) (h0 := K.C.h0) (hmono := K.C.hmono) hC hJ hB₀ hB
    (p1wi_atl_sm K.C.hA)
    (fun y => Ring.mul_inverse_cancel _ (p1bvg_isUnit_transport (K.C.u y) (η y)))
    (fun y => Ring.inverse_mul_cancel _ (p1bvg_isUnit_transport (K.C.u y) (η y)))
    (fun y => ncM_localAddition.transport_comp_J jStd (K.C.u y) (η y))
    (p1ktw_trs_M hB₀ hB η hex) (p1wi_trs_M hB₀.three hB.three η hex) (p1olbCo y).1
    (p1wi_class_smooth (X := sphere3) rfl hζ) (hid ζ ▸ hw)

end Sm

/-! ## 5. The charts with one node -/

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (hO : P1hfOK hA δ h0 hmono hD D) (h1 : ∀ j, A.s0 j = 1)

local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D
local notation "ηη" => p1NEta hA δ h0 hmono hD

/-- The level of the vectors over `(0, η)`, `η` of level `m`. -/
theorem p1kt_N_zero {m k : ℕ} (hk : k ≤ m + 1) (x : OO) (ha0 : x.1.1 = 0)
    (hx : P1jcReg twoSpheres (3 + m) (δ m) (p1hfMap0 D.A (ηη x.1.2))) :
    P1ktW (δ 0) (2 + k) (δ k) (p1hfObj hO x).dom (p1hfObj hO x).u
      (fun v => p1htRdL F x v ∈ range ((ntFib F.C).toBase k)) (p1htAt F hO x).Rep := by
  have : Fact (3 ≤ 3 + m) := ⟨Nat.le_add_right 3 m⟩
  have := p1kt_kr hk
  have e : p1htAt F hO x = p1htAtZero F hO x ha0 := dif_pos ha0
  rw [e]
  refine P1ktW.objEq _ _ ?_
  have H := p1ht_hyp F x
  have hB := p1kt_base_two (Neck.δ_nonneg δ h0 hmono m) hx
  rw [← p1ht_map0 F x] at hB
  have h3 := p1kt_tree_level F.C F.hL (3 + m) k
    (ntKEta F.C (p1htι hA h0 hmono hD F 0 x.1.2)) (fun z => H.unit z)
    (p1ht_adm0 D.A fun w => NTSph.contMDiff_comp sphTree2.k w) hB (p1htRdL F x)
  have h4 : P1ktW (F.C.δ 0) (2 + k) (F.C.δ k) sphTree2.X (p1hfMap0 D.A (ηη x.1.2))
      (fun v => p1htRdL F x v ∈ range ((ntFib F.C).toBase k))
      ((p1htAtTree F hO x ha0).mapEq (p1ht_map0 F x)).Rep := P1ktW.mapEq _ _ h3
  have hd : ∀ j, F.C.δ j = δ j := fun j => (congrFun F.hδe j).symm
  rw [hd, hd] at h4
  exact P1ktW.set (X := twoSpheres) h4.two _ _ _

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub : p1hfOb hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO ⊆ ⋃ i, Ob i)

/-- **The charts with one node**: at the points `(0, η)` of level `m`. -/
theorem p1kt_w_N (hδm : ∀ m, δ m < 2 * Real.pi) {m k : ℕ} (hk : k ≤ m + 1) (x : OO)
    (ha0 : x.1.1 = 0) (hx : (ULift.up x : (p1htBd (haut := haut) F hO h1 hsub).toB.O) ∈
      (p1htBd (haut := haut) F hO h1 hsub).toB.P.levelSet m) :
    P1ktWp (p1htBd (haut := haut) F hO h1 hsub).toB k (δ k) m (ULift.up x) := by
  intro y hy ζ hζ hr
  have hx2 : (ULift.down ((p1htBd (haut := haut) F hO h1 hsub).toB.p y)) = x :=
    congrArg ULift.down hy
  subst hx2
  have h2 := (p1kt_two_level hA hG δ h0 hmono hD D.A m (hδm m) _).1
    ((p1kt_level_parDom (V := ℂ) m _).1 ((p1kt_level_retract _ _ m _).1 hx))
  refine (p1kt_bg_dl _ _ _ hk y hx).trans ?_
  exact p1kt_N_zero F hO hk _ ha0 h2 _ ζ hζ hr

end N

/-! ## 6. The charts at a triple point -/

section Real

variable {L : Type 1} [AddCommGroup L] [Module ℝ L] {g₀ : L} {J : L → L} {d δ : ℝ} {r : ℕ}
  {Lv : L → Prop}

/-- `P1ktW` for the relation of a realisation. -/
def P1ktWP (d : ℝ) (r : ℕ) (δ : ℝ) (Lv : L → Prop) {m : ℕ} {X : NodalSurface m} {u : X.S → S2}
    (P : P1Bz10At L g₀ J X u) : Prop := P1ktW d r δ X u Lv P.Rep

lemma P1ktWP.map {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (e : u' = u)
    {P : P1Bz10At L g₀ J X u} (h : P1ktWP d r δ Lv P) : P1ktWP d r δ Lv (p1bz13Map e P) :=
  P1ktW.map e h

lemma P1ktWP.eq {m : ℕ} {b : ℝ} {α β : StableMap omS2 m 3 b} (e : α = β)
    {P : P1Bz10At L g₀ J β.dom β.u} (h : P1ktWP d r δ Lv P) : P1ktWP d r δ Lv (p1bz13Eq e P) :=
  P1ktW.eq e h

lemma P1ktWP.forget {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} {P : P1Bz10At L g₀ J X u}
    (h : P1ktWP d r δ Lv P) (ι : Fin n ↪ Fin m) : P1ktWP d r δ Lv (p1bz13Forget P ι) :=
  P1ktW.forget (X := X) h ι

lemma P1ktWP.set {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} {P : P1Bz10At L g₀ J X u}
    (h : P1ktWP d r δ Lv P) (z : Fin n → X.S) (hz : Injective z)
    (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p) : P1ktWP d r δ Lv (p1bz13Set P z hz hzn) :=
  P1ktW.set (X := X) h z hz hzn

lemma P1ktWP.two {u : S2 ⊕ S2 → S2} {P : P1Bz10At L g₀ J sphTree2.X u} (h : P1ktWP d r δ Lv P) :
    P1ktWP d r δ Lv (p1bz13Two P) := P1ktW.two h

end Real

section T

variable {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D)
  (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)

local notation "OT" => p1hgO C isCutoff_stdCutoff D

/-- The relation over `a = 0`, on the nodal sphere. -/
theorem p1kt_T_R0 {m k : ℕ} (hk : k ≤ m + 1) (x : OT) (ha0 : x.1.1.2 p1nbJ = 0)
    (hB : P1ktwBase (X := sphTree2.X) (3 + m) (NTSph.comp sphTree2.k)
      fun y => p1Mob (D.A.c y) (ntExp ntCentre2 C.L (ntKEta C x.1.2) y)) :
    P1ktW (C.δ 0) (2 + k) (C.δ k) sphTree2.X
      (fun y => p1Mob (D.A.c y) (ntExp ntCentre2 C.L (ntKEta C x.1.2) y))
      (fun v => p1khRdT (C := C) x.1.1 v ∈ range ((ntFib C).toBase k)) (p1hyAt0 F h x ha0).Rep := by
  have : Fact (3 ≤ 3 + m) := ⟨Nat.le_add_right 3 m⟩
  have := p1kt_kr hk
  have H := (p1hy_hyp F x).1
  exact p1kt_tree_level C F.hL (3 + m) k (ntKEta C x.1.2) (fun z => H.unit z)
    (p1ht_adm0 D.A fun w => NTSph.contMDiff_comp sphTree2.k w) hB (p1khRdT (C := C) x.1.1)

/-- The level of the vectors over a point with gluing parameter `0` and level `m`, for the object. -/
theorem p1kt_T_zero {m k : ℕ} (hk : k ≤ m + 1) (x : OT) (ha0 : x.1.1.2 p1nbJ = 0)
    (hx : P1jcReg twoSpheres (3 + m) (C.δ m) (p1hfMap0 D.A (p1NEta (p1nb_isStdNeck C) C.δ C.h0
      C.hmono (p1nb_dense C) (p1nbIncl C hle x.1.2)))) :
    P1ktW (C.δ 0) (2 + k) (C.δ k) (p1hyOb hle hE h x).dom (p1hyOb hle hE h x).u
      (fun v => p1khRdT (C := C) x.1.1 v ∈ range ((ntFib C).toBase k)) (p1hyAt F hle hE h x).Rep := by
  have : Fact (3 ≤ 3 + m) := ⟨Nat.le_add_right 3 m⟩
  have := p1kt_kr hk
  have e : p1hyAt F hle hE h x = p1hyAt0' F hle hE h x ha0 := dif_pos ha0
  rw [e]
  have H := (p1hy_hyp F x).1
  have hB := p1kt_base_two (Neck.δ_nonneg C.δ C.h0 C.hmono m) hx
  rw [p1hy_map0 F hle x.1.2] at hB
  have h3 := p1kt_T_R0 F h hk x ha0 hB
  exact P1ktWP.eq _ ((((P1ktWP.two (P := p1hyAt0 F h x ha0) h3).map (X := twoSpheres)
    (p1hy_map0 F hle x.1.2)).set (X := twoSpheres)
      (p1TripMarked D.l (p1hgParC hle hE x).κ)
      (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj
      (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).not_nodal).forget p1TripLab)

variable (h1 : ∀ j, (ntA2 C).s0 j = 1) {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hgOb C hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

/-- **The charts at a triple point**: at the points of level `m` with gluing parameters `0`, for every
position of the marked point. -/
theorem p1kt_w_T {m k : ℕ} (hk : k ≤ m + 1) (x : OT) (ha0 : x.1.1.2 = 0)
    (hx : (ULift.up x : (p1hyBd F hle hE h1 h haut hs).toB.O) ∈
      (p1hyBd F hle hE h1 h haut hs).toB.P.levelSet m) :
    P1ktWp (p1hyBd F hle hE h1 h haut hs).toB k (C.δ k) m (ULift.up x) := by
  intro y hy ζ hζ hr
  have hx2 : (ULift.down ((p1hyBd F hle hE h1 h haut hs).toB.p y)) = x := congrArg ULift.down hy
  subst hx2
  have h0 := (p1kt_level_parDom (V := ℂ × (Fin sphTree2.k → ℂ)) m _).1
    ((p1kt_level_retract _ _ m _).1 hx)
  have h2 := (p1kt_two_level (p1nb_isStdNeck C) (p1nb_glueCharts C) C.δ C.h0 C.hmono
    (p1nb_dense C) D.A m (C.hδ m) (p1nbIncl C hle _)).1 (by
      refine (mem_range_toBase_ofSubspace _ _ m _).2 ?_
      rw [p1nbIncl_val C hle]
      exact (mem_range_toBase_ofSubspace _ _ m _).1 h0)
  refine (p1kt_bg_dl _ _ _ hk y hx).trans ?_
  exact p1kt_T_zero F hle hE h hk _ (congrFun ha0 p1nbJ) h2 _ ζ hζ hr

end T

/-! ## 7. The charts on the chain of three spheres -/

section C

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} (F : P1hzFit C D.r) (h : P1hhOK C D)

local notation "OC" => p1hhO C isCutoff_stdCutoff D

/-- The level of the vectors over `(0, 0, η)`, `η` of level `m`. -/
theorem p1kt_C_zero {m k : ℕ} (hk : k ≤ m + 1) (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 = 0)
    (hx : P1jcReg chain3.X (3 + m) (C.δ m) (D.A.act (p1hhU C x.1.2))) :
    P1ktW (C.δ 0) (2 + k) (C.δ k) (p1hhObj h x).dom (p1hhObj h x).u
      (fun v => p1hzRdL x v ∈ range ((ntFib C).toBase k)) (p1hzAt F h x).Rep := by
  have : Fact (3 ≤ 3 + m) := ⟨Nat.le_add_right 3 m⟩
  have := p1kt_kr hk
  have H := (p1hz_reg F x).1
  have hB : P1ktwBase (X := chain3.X) (3 + m) (NTSph.comp chain3.k) (D.A.act (p1hhU C x.1.2)) :=
    p1kt_base_of_reg (p1wiComps_comp chain3.k) (NTSph.ntJ_comp chain3.k)
      (Neck.δ_nonneg C.δ C.h0 C.hmono m) hx
  rw [← p1hz_map00 F x] at hB
  have h3 : P1ktW (C.δ 0) (2 + k) (C.δ k) chain3.X
      (fun y => p1Mob (D.A.c y) (ntExp ntCentre3 C.L (ntKEta C x.1.2) y))
      (fun v => p1hzRdL x v ∈ range ((ntFib C).toBase k)) (p1hzR00 F h x h₁ h₂).Rep :=
    p1kt_tree_level C F.hL (3 + m) k (ntKEta C x.1.2) (fun z => H.unit z) (p1hz_adm_ch D.A) hB
      (p1hzRdL x)
  have h4 : P1ktW (C.δ 0) (2 + k) (C.δ k) (p1hhObj5 h x).dom (p1hhObj5 h x).u
      (fun v => p1hzRdL x v ∈ range ((ntFib C).toBase k)) (p1hzAt5 F h x).Rep := by
    rw [p1hzAt5, dif_pos h₁, dif_pos h₂]
    exact P1ktW.hzObj (p1hhObj5_of_00 h x h₁ h₂) _
      (P1ktW.hzMap (X := chain3.X) (p1hz_map00 F x) (p1hzR00 F h x h₁ h₂) h3)
  exact P1ktW.forget (X := (p1hhObj5 h x).dom) h4 (p1cdLab D.lab)

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hhOb C isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

/-- **The charts on the chain of three spheres**: at the points `(0, 0, η)` of level `m`. -/
theorem p1kt_w_C {m k : ℕ} (hk : k ≤ m + 1) (x : OC) (ha0 : x.1.1 = 0)
    (hx : (ULift.up x : (p1hzBd F h haut hs).toB.O) ∈ (p1hzBd F h haut hs).toB.P.levelSet m) :
    P1ktWp (p1hzBd F h haut hs).toB k (C.δ k) m (ULift.up x) := by
  intro y hy ζ hζ hr
  have hx2 : (ULift.down ((p1hzBd F h haut hs).toB.p y)) = x := congrArg ULift.down hy
  subst hx2
  have h2 := (p1kt_nt_level C D.A m _).1 ((p1kt_level_parDom (V := ℂ × ℂ) m _).1
    ((p1kt_level_retract _ _ m _).1 hx))
  refine (p1kt_bg_dl _ _ _ hk y hx).trans ?_
  refine p1kt_C_zero F h hk _ (congrArg Prod.fst ha0) (congrArg Prod.snd ha0) ?_ _ ζ hζ hr
  rw [p1hhU, F.hL]
  exact h2

end C

end GWMemoir
