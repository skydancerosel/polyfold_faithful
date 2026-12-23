import GWMemoir.P1Ka3

/-!
# The fibre maps between two charts at twisted nodal centres, at the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17,
Proposition 3.39 (p. 114) and Theorem 1.10 (p. 8): near a point over `a = 0` the vectors of the
fibres of two charts at twisted centres with one node correspond by the pull-back of `(0,1)`-forms
along the isomorphisms of the objects, and this is an sc-smooth map of the fibres on `[0]` and
`[1]`.

* `P1kaRad r`: the bound of the radius for the fibre maps; `p1ka_exists_rad`;
* **`p1ka4_forms`**: fibre maps `T(q)` near a nodal point which carry a pair representing a form on
  the first object to a pair representing its pull-back on the second object;
* **`p1ka4_half`**: the condition `P1kaHalf` at the nodal points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The bound of the radius -/

section Rad

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The bound of the radius for the fibre maps**, for one atlas `As` of the glued sphere and one
bound `rb` of the gluing parameter. -/
def P1kaRadOf (As : SectionAtlas (E := E2) sphere3 ncMU) (rb r : ℝ) : Prop :=
  ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → P1bwtRad hA δ h0 hmono hD As x rb

/-- **The bound of the radius for the fibre maps.** -/
def P1kaRad (r : ℝ) : Prop := ∃ (As : SectionAtlas (E := E2) sphere3 ncMU) (rb : ℝ),
  DiscsInCharts As ∧ 0 < rb ∧ P1kaRadOf hA δ h0 hmono hD As rb r

variable {hA δ h0 hmono hD}

lemma P1kaRad.mono {r r' : ℝ} (h : P1kaRad hA δ h0 hmono hD r) (hr : r' ≤ r) :
    P1kaRad hA δ h0 hmono hD r' := by
  obtain ⟨As, rb, h1, h2, h3⟩ := h
  exact ⟨As, rb, h1, h2, fun x hx => h3 x (hx.trans_le hr)⟩

/-- Two radii have the same atlas and the same bound. -/
lemma P1kaRad.pair {r r' : ℝ} (h : P1kaRad hA δ h0 hmono hD r) (h' : P1kaRad hA δ h0 hmono hD r') :
    ∃ (As : SectionAtlas (E := E2) sphere3 ncMU) (rb : ℝ), DiscsInCharts As ∧ 0 < rb ∧
      P1kaRadOf hA δ h0 hmono hD As rb r ∧ P1kaRadOf hA δ h0 hmono hD As rb r' := by
  rcases le_total r r' with hr | hr
  · obtain ⟨As, rb, h1, h2, h3⟩ := h'
    exact ⟨As, rb, h1, h2, fun x hx => h3 x (hx.trans_le hr), h3⟩
  · obtain ⟨As, rb, h1, h2, h3⟩ := h
    exact ⟨As, rb, h1, h2, h3, fun x hx => h3 x (hx.trans_le hr)⟩

variable (hA δ h0 hmono hD)

/-- **The bound holds for all small radii.** -/
theorem p1ka_exists_rad (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1) :
    ∃ r > 0, P1kaRad hA δ h0 hmono hD r := by
  obtain ⟨As, hAs, -⟩ := p1brc14_exists_atlas
  obtain ⟨ε, hε, rb, hrb, -, H⟩ := p1bwt_exists_rad hA δ h0 hmono hD hG hs1 As
  obtain ⟨r, hr, K⟩ := p1bwt_C0_of_norm hA δ h0 hmono hD hε
  exact ⟨r, hr, As, rb, hAs, hrb, fun x hx => H x (K x hx)⟩

end Rad

/-! ## 2. The forms -/

section Forms

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < C.δ 0}
  {D D' : P1hfDat}

local notation "OO" => p1hfO hA C.δ C.h0 C.hmono hD hG hσ hδ0 isCutoff_stdCutoff D
local notation "OO'" => p1hfO hA C.δ C.h0 C.hmono hD hG hσ hδ0 isCutoff_stdCutoff D'
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
local notation "ηη" => p1NEta hA C.δ C.h0 C.hmono hD

/-- Isomorphisms between objects of a chart and other objects are unique. -/
lemma p1ka4_uniq {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {hD : P1NDense hA δ h0 hmono} {hδ0 : 0 < δ 0} (hO : P1hfOK hA δ h0 hmono hD D)
    (y : p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D) {β : StableMap omS2 3 3 (δ 0)}
    (g g' : (p1hfObj hO y).Iso β) : g = g' := by
  have h := p1hf_aut hO y (g.trans g'.symm)
  refine StableMap.Iso.ext fun x => ?_
  have h1 : g'.φ.φ.symm (g.φ.φ x) = x := congrArg (fun k => (StableMap.Iso.φ k).φ x) h
  exact (g'.φ.φ.apply_symm_apply (g.φ.φ x)).symm.trans (congrArg g'.φ.φ h1)

set_option maxHeartbeats 1600000 in
-- the lift, the data of the fibre maps and the two cases of the forms are combined
/-- **The fibre maps near a nodal point and the pull-back of forms.** -/
theorem p1ka4_forms (hC1 : ∀ o, C.A.s0 o = 1) (hs1 : ∀ j, A.s0 j = 1)
    (hδ : ∀ m, C.δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
    (hO : P1hfOK hA C.δ C.h0 C.hmono hD D) (hO' : P1hfOK hA C.δ C.h0 C.hmono hD D')
    (hN : P1hkNeck hA C.δ C.h0 C.hmono hD D.r) (hN' : P1hkNeck hA C.δ C.h0 C.hmono hD D'.r)
    (hR : P1kaRad hA C.δ C.h0 C.hmono hD D.r) (hR' : P1kaRad hA C.δ C.h0 C.hmono hD D'.r)
    (x : OO) (x' : OO') (hx : x.1.1 = 0)
    (hi : Nonempty ((p1hfObj hO x).Iso (p1hfObj hO' x'))) :
    ∃ (G : Set ((parDom ℂ EA) 0)) (b : (parDom ℂ EA) 0 → ℂ)
      (T : (parDom ℂ EA) 0 → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G ∧ x.1 ∈ G ∧
      IsScSmooth (E := parDom ℂ EA) (F := ScBanach.const ℂ) G b ∧ b x.1 = 0 ∧
      P1BvFib (V := ℂ) (W := EA) (X := ntFib C) (Y := ntFib C) G T ∧
      ∀ (y : OO) (y' : OO'), y.1 ∈ G → Nonempty ((p1hfObj hO y).Iso (p1hfObj hO' y')) →
        y'.1.1 = b y.1 ∧
        ∀ (g : (p1hfObj hO y).Iso (p1hfObj hO' y')) (w : (ntFib C) 0)
          (ζ : Form E2 (p1hfObj hO y).dom),
          P1kaOut C D.A (p1ncLN D.lab) y.1.1 (ηη y.1.2) w (p1hfObj hO y) ζ →
          P1kaInt C D'.A (p1ncLN D'.lab) y'.1.1 (ηη y'.1.2) (T y.1 w) (p1hfObj hO' y')
            (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨hx', hlab, e, f, e0, e2, f0, f1, f2, r1, r2⟩ := p1hk5_iso_zero hO hO' x x' hx hi
  have hUo : IsOpen {y : (parDom ℂ EA) 0 | ‖y.2‖ < D.r} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hUd := p1nsi_isScDomain (Y := parDom ℂ EA) hUo
  have hn : ‖x'.1.2‖ < D'.r := p1hf_norm_lt x'
  have hns : ∀ s ∈ {y : (parDom ℂ EA) 0 | ‖y.2‖ < D.r}, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (C.δ 0) (ηη s.2) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4 := fun s hs => hN _ hs
  obtain ⟨V₁, P, X, hVU, L, hPs, hPa, hV⟩ := p1ka2_lift hA hD hG hs1 hA hD hG hσ hs1 hδ0 hδ hW
    isCutoff_stdCutoff D.A D'.A (S := parDom ℂ EA) (U := {y | ‖y.2‖ < D.r}) hUo (s₀ := x.1)
    (p1hf_norm_lt x) (a := fun y => y.1)
    ((ScBanach.prodFstOp (ScBanach.const ℂ) EA).isScSmooth hUd) (x := fun y => y.2)
    ((ScBanach.prodSndOp (ScBanach.const ℂ) EA).isScSmooth hUd) hx hns
    e0 e2 f2 (Or.inl ⟨f0, f1⟩) r1 r2 (hO'.nondeg hG hs1 hn)
    (N₂ := {y | ‖y‖ < D'.r}) (isOpen_lt continuous_norm continuous_const)
    (fun y hy => (hN' y hy).imp fun _ k => k.1) hn D'.spos
  have hV₁d := p1nsi_isScDomain (Y := parDom ℂ EA) L.isOpen
  obtain ⟨g₀, Λg, h₁, G₀, B, N, Ψp, Ψm, hm, hG₀, Tr, hdisc⟩ := p1ka2_exists_tr C hA hD hA hD hG L
    hPs hPa (fun s hs => (hV s hs).2.2.1)
    ((ScBanach.prodFstOp (ScBanach.const ℂ) EA).isScSmooth hV₁d)
    ((ScBanach.prodSndOp (ScBanach.const ℂ) EA).isScSmooth hV₁d)
  obtain ⟨b₀, hbs, hb₀, -⟩ := p1ng1_exists_bg hA C.δ C.h0 C.hmono (hs1 _) (hs1 _) hδ
  obtain ⟨As, rb, hAs, hrb, k1, k2⟩ := hR.pair hR'
  have hsm : ∀ᶠ y in 𝓝 x.1.2, P1bxSmN C.δ C.h0 C.hmono hA hD y := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (p1hf_norm_lt x)] with y hy
    obtain ⟨ζ, z1, z2⟩ := hN y hy
    exact ⟨ζ, _, z1, z2⟩
  obtain ⟨G, T, g1, g2, g3, g4, g5⟩ := p1hn_exists C hC1 hAs hA hD hG hs1 hA hD hG hs1 Tr hb₀ hbs
    hrb hm hx (k1 _ (p1hf_norm_lt x)) (k2 _ (by rw [L.snd_base]; exact hn)) hsm
  have hGV : G ⊆ V₁ := g3.trans hG₀
  refine ⟨G, fun s => (P s).1, T, g1, g2, L.fst_smooth.of_subset
    (p1nsi_isScDomain (Y := parDom ℂ EA) g1) hGV, L.fst_base, g4, fun y y' hy hyy => ?_⟩
  have hy₁ := hGV hy
  -- the object over the image
  obtain ⟨m1, m2, m3, m4⟩ := hV y.1 hy₁
  let y₂ : OO' := ⟨((P y.1).1, X y.1),
    (mem_p1NO hA C.δ C.h0 C.hmono hD hG hσ hδ0 isCutoff_stdCutoff).2 ⟨m3, m4, m1⟩, m2⟩
  have hiso : Nonempty ((p1hfObj hO y).Iso (p1hfObj hO' y₂)) := by
    have n1 := p1hk4_nf_N hO y
    have n2 := p1hk4_nf_N hO' y₂
    rw [← hlab] at n2
    refine p1hk4_iso_of_rel (f := p1Std) (DB := p1ttCf p1tcK1 p1tcK2 p1tcDp (P y.1))
      (DC := p1ttCg p1tcK1 p1tcK2 p1tcDm (P y.1)) n1 n2 (L.zero _ hy₁)
      (fun i => ?_) (L.D0 _ hy₁) ?_ ?_ (fun ha => L.rel_zero _ hy₁ ha) fun ha => L.rel_ne _ hy₁ ha
    · by_cases hi : p1ncLN D.lab i = 2
      · exact Or.inl ⟨hi, hi⟩
      · exact Or.inr ⟨hi, hi, p1Mob_std _⟩
    · rw [L.C0 _ hy₁, f0, p1Mob_std]
    · rw [L.C1 _ hy₁, f1, p1Mob_std]
  obtain rfl : y₂ = y' := by
    obtain ⟨i1⟩ := hiso
    obtain ⟨i2⟩ := hyy
    exact p1hf_inj hO' _ _ hs1 (i1.symm.trans i2)
  refine ⟨rfl, fun g w ζ hζ => ?_⟩
  have huniq : ∀ g g' : (p1hfObj hO y).Iso (p1hfObj hO' y₂), g = g' := p1ka4_uniq hO y
  have H := g5 y.1 hy w
  have hCj : ∀ j : Fin 3, j ≠ 2 →
      p1Mob (p1ttCg p1tcK1 p1tcK2 p1tcDm (P y.1)) (pt j) = pt j := fun j hj => by
    fin_cases j
    · exact (L.C0 _ hy₁).trans f0
    · exact (L.C1 _ hy₁).trans f1
    · exact absurd rfl hj
  constructor
  · intro ha'
    have ha : y.1.1 = 0 := (L.zero _ hy₁).2 ha'
    obtain ⟨hz, F, F1, F2, F3⟩ := hζ.zero ha
    obtain ⟨s1, s2, s3, s4⟩ := L.rel_zero _ hy₁ ha
    have hz' : P1NMarkAdm fun i => p1ncZ (p1ncLN D'.lab i) := p1ncZ_adm (p1ncLN_surj _)
    refine ⟨hz', p1hn10_goal_geo_zero huniq ha ha' hz hz' s1 s2 (fun i => ?_) s3 s4 H F1 F2 F3 g⟩
    rw [← hlab]
    by_cases hj : p1ncLN D.lab i = 2
    · rw [hj]; exact congrArg Sum.inl (L.D0 _ hy₁)
    · rw [p1ncZ_ghost hj]; exact congrArg Sum.inr (hCj _ hj)
  · intro ha'
    have ha : y.1.1 ≠ 0 := fun h => ha' ((L.zero _ hy₁).1 h)
    obtain ⟨hQ, F, F1, F2, F3⟩ := hζ.ne ha
    obtain ⟨s1, s2⟩ := L.rel_ne _ hy₁ ha
    obtain ⟨hQ', -⟩ := p1hk4_domSa D'.lab ha' (p1hf_a_half y₂)
    obtain ⟨ρ, ρ', r, d1, d2, d3, d4, d5, d6, d7⟩ := hdisc _ (g3 hy) ha
    refine ⟨hQ', p1hn10_goal_geo_ne huniq ha ha' (p1hf_a_half y) (p1hf_a_half y₂) d1 d2 d3 d4 d5
      d6 d7 s2 hQ hQ' (fun i => ?_) s1 H F1 F2 F3 g⟩
    rw [← hlab]
    by_cases hj : p1ncLN D.lab i = 2
    · rw [hj]; exact L.D0 _ hy₁
    · rw [p1ncQ_ghost _ hj, p1ncQ_ghost _ hj]
      exact (s2 _).trans (congrArg _ (hCj _ hj))

end Forms

/-! ## 3. The condition at the nodal points -/

section Half

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D D' : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (F' : P1htFit (A := A) δ D'.r) (hC : F'.C = F.C)
  (h1 : ∀ j, A.s0 j = 1) (hδ : ∀ m, δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw)
  (hO : P1hfOK hA δ h0 hmono hD D) (hO' : P1hfOK hA δ h0 hmono hD D')
  (hN : P1hkNeck hA δ h0 hmono hD D.r) (hN' : P1hkNeck hA δ h0 hmono hD D'.r)
  (hR : P1kaRad hA δ h0 hmono hD D.r) (hR' : P1kaRad hA δ h0 hmono hD D'.r)

local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D
local notation "OO'" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D'

include hC h1 hδ hW hN hN' hR hR' in
/-- **The fibre maps between two charts at twisted nodal centres** near a nodal point are the
pull-back of the `(0,1)`-forms. -/
theorem p1ka4_half (x : ULift.{1} OO) (x' : ULift.{1} OO') (hx : x.down.1.1 = 0)
    (hi : Nonempty ((p1hfObj hO x.down).Iso (p1hfObj hO' x'.down))) :
    P1kaHalf (W := p1NEuSc hA δ h0 hmono hD) (Φ := p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C))
      (fun y : ULift.{1} OO => p1hfObj hO y.down) (fun y v ζ => (p1htAt F hO y.down).Rep v ζ)
      (W' := p1NEuSc hA δ h0 hmono hD) (Φ' := p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F'.C))
      (fun y : ULift.{1} OO' => p1hfObj hO' y.down) (fun y v ζ => (p1htAt F' hO' y.down).Rep v ζ)
      x := by
  obtain ⟨C, a1, a2, a3, a4, a5, a6, a7, a8⟩ := F
  obtain ⟨C', b1, b2, b3, b4, b5, b6, b7, b8⟩ := F'
  obtain rfl : C' = C := hC
  subst a2
  obtain ⟨G₀, b, T, g1, g2, g3, g4, g5, g6⟩ :=
    p1ka4_forms C' a3 h1 hδ hW hO hO' hN hN' hR hR' x.down x'.down hx hi
  set Φ := p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam C') with hΦ
  set G : Set ((parDom ℂ (p1NEuSc hA C'.δ C'.h0 C'.hmono hD)) 0) := G₀ ∩ b ⁻¹' {z | ‖z‖ < Φ.r}
    with hGdef
  have hGo : IsOpen G := g3.isSc1.isSc0.continuousOn_base.isOpen_inter_preimage g1
    (isOpen_lt continuous_norm continuous_const)
  have hxG : x.down.1 ∈ G := ⟨g2, by
    change ‖b x.down.1‖ < Φ.r
    rw [g4, norm_zero]; exact Φ.r_pos⟩
  have hGd := p1nsi_isScDomain (Y := parDom ℂ (p1NEuSc hA C'.δ C'.h0 C'.hmono hD)) hGo
  have hP := p1by_fib_P (V' := ℂ) (W := p1NEuSc hA C'.δ C'.h0 C'.hmono hD) Φ hGo
    (g3.of_subset hGd inter_subset_left) fun q hq => hq.2
  have hT := g5.mono hGo (G' := G) inter_subset_left
  refine ⟨G, fun q => (Φ.P (b q) 0 : Φ.X 0 →L[ℝ] Φ.X 0).comp (T q), hGo, hxG,
    P1BvFib.comp hGo hP hT, fun y y' hy hyy => ?_⟩
  obtain ⟨k1, k2⟩ := g6 y.down y'.down hy.1 hyy
  refine ⟨fun ζ _ => ?_, fun t ht f v ζ hv => ?_⟩
  · change Φ.P y'.down.1.1 0 (Φ.P (b y.down.1) 0 (T y.down.1 ζ)) = Φ.P (b y.down.1) 0 (T y.down.1 ζ)
    rw [k1]
    exact p1b3Rho_idem C' _ _
  · obtain ⟨m1, m2⟩ := p1ka3_out _ hO y.down v ζ hv
    refine p1ka3_in _ hO' y'.down (T y.down.1 v.1.down) (t v) _ ?_ ⟨fun z => ?_, ?_⟩
    · refine (ht v).trans ?_
      rw [k1]; rfl
    · have h := NodalSurface.Iso.pullbackForm_mem jStd f.symm.φ (x := z) (m1 _)
      have e : (p1hfObj hO y.down).u (f.symm.φ.φ z) = (p1hfObj hO' y'.down).u z := f.symm.comm z
      rw [e] at h
      exact h
    · exact k2 f _ ζ m2

variable {ι ι' : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub : p1hfOb hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO ⊆ ⋃ i, Ob i)
  {Ob' : ι' → Set (StableMap omS2 3 3 (δ 0))}
  {haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub' : p1hfOb hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO' ⊆ ⋃ i, Ob' i)

/-- The bundle chart with forms of `p1htBd` is the one of `p1kaB`. -/
lemma p1ka4_toB : (p1htBd (haut := haut) F hO h1 hsub).toB =
    p1kaB (p1hf_isScRetract hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D)
      (p1hfO0 hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D) (p1htDB hG hσ hδ0 F)
      (fun y : ULift.{1} OO => p1hfObj hO y.down)
      (fun y v ζ => (p1htAt F hO y.down).Rep v ζ) := rfl

include hC hδ hW hN hN' hR hR' in
/-- **The bundles with forms over two charts at twisted nodal centres are locally comparable at the
nodal points**: near a point over `a = 0` the pull-back of the `(0,1)`-forms along the unique
isomorphisms is a local strong bundle isomorphism over the local sc-diffeomorphism of the bases. -/
theorem p1ka4_locAt (q : (p1htBd (haut := haut) F hO h1 hsub).toB.O)
    (q' : (p1htBd (haut := haut') F' hO' h1 hsub').toB.O) (hq : (ULift.down q : OO).1.1 = 0)
    (hi : Nonempty ((p1hfObj hO (ULift.down q)).Iso (p1hfObj hO' (ULift.down q')))) :
    P1zbLocAt (p1htBd (haut := haut) F hO h1 hsub).toB
      (p1htBd (haut := haut') F' hO' h1 hsub').toB q q' := by
  have g1 := p1ht_good (haut := haut) F hO h1 hsub
  have g2 := p1ht_good (haut := haut') F' hO' h1 hsub'
  have hq' : (ULift.down q' : OO').1.1 = 0 := (p1hk5_iso_zero hO hO' _ _ hq hi).1
  exact p1ka_locAt_of_halves (V := ℂ) (V' := ℂ) g1 g2
    (p1hk5_locAt h1 h1 hδ hW hO hO' hN hN' q q' hq hi)
    (p1ka4_half F F' hC h1 hδ hW hO hO' hN hN' hR hR' q q' hq hi)
    (p1ka4_half F' F hC.symm h1 hδ hW hO' hO hN' hN hR' hR q' q hq' (hi.map fun f => f.symm))

end Half

end GWMemoir
