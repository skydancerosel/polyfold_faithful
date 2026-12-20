import GWMemoir.P1CSmInv14

/-!
# The inverse of the corner chart map into the smooth chart: from an ambient sc-smooth map to
`P1CSmInvLoc`, and the margin

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

As for `T` (`GWMemoir.P1TSmInv8`), the inverse is built in the chart coordinates
`x = (ψ_{p₀}(p), ξ)` of `Ψ_sm` at `p₀`, as a map `F` from an open set `O'` into the ambient space
`(ℂ × ℂ) ⊕ E_c` of the corner chart, sc-smooth on `O'` with values in the cut set `O_C`.  If `F`
inverts `τ_C` on the points with `x ∈ O'` (`P1cfiAmb`), `z ↦ F(x(z))` is sc-smooth on
`p1nfiDom p₀ O'` (`p1cfi_isScSmoothOn`), and **`p1cst_invLoc_of_amb`** gives `P1CSmInvLoc`.

* **`p1cg11_mem_img`**: the glued map of type `11` at `S_{a₁}⁻¹ y` lies in the domain of
  `ex_y⁻¹`; hence the margin `1 + ⟪c(y), G(S_{a₁}⁻¹ y)⟫` is positive (`p1cg11_margin_pos`);
* **the margin** (`p1cfiMg`, `p1cfi_margin`): `1 + ⟪c(y), T'_x(y)⟫` for the target map
  `T'_x = M_κ⁻¹ M_{p(w)} ex_id(ξ) Θ_C(α(x))⁻¹` is jointly continuous and, if positive at `x₀`,
  at least `2m > 0` near `x₀` uniformly in `y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The glued map of type `11` lies in the domain of `ex⁻¹` -/

/-- **The glued map of type `11` at `S_{a₁}⁻¹ y` lies in the domain of `ex_y⁻¹`.** -/
theorem p1cg11_mem_img {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ)
    (ha₂ : a₂ ∈ t4kΛ) (η : Section E2 chain3.X) (y : S2) :
    p1cgGl11 (ntExp ntCentre3 p1NLoc η) β a₁ a₂ ((p1tsS a₁).symm y) ∈ p1NLocImg y := by
  set w := (p1tsS a₁).symm y with hw
  have hSw : p1tsS a₁ w = y := Diffeomorph.apply_symm_apply _ _
  by_cases hcase : w = -pt 2 ∨ 1 ≤ ‖nodeU_chart w‖
  · have hfar : w = -pt 2 ∨ Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart w‖ :=
      hcase.imp_right fun h => (p1ci_exp_le_one ha₂).trans h
    rw [p1cg11_eq_10 _ hβ hfar, p1cgGl10_inl, p1cgSc_eq_S ha₁, hSw, p1cg_W1_eq]
    exact p1nfi_gl_mem_img hβ ha₁ _ y
  · push Not at hcase
    obtain ⟨hy, h1⟩ := hcase
    rw [p1cg11_neck2 (L := p1NLoc) (hR := p1cgRead_loc η) hβ ha₁.1 ha₁.2 a₂ hy h1.le]
    have hht : 1 / 2 ≤ p1nsHt y := by
      rw [← hSw]; linarith [p1ci_ht_S ha₁ hy h1.le]
    intro h
    change 1 + inner ℝ (p1lCen (y : E3))
      (((extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm (nodeSec_G β a₂ (p1cgZeta2 η) w) : S2) : E3) = 0
      at h
    rw [p1ns_cen_eq hht] at h
    set Y : S2 := (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm (nodeSec_G β a₂ (p1cgZeta2 η) w)
      with hYdef
    refine p1ng_symm_ne (nodeSec_G β a₂ (p1cgZeta2 η) w) (Subtype.ext ?_)
    rw [← hYdef]
    have hn := p1m_one_sub_inner Y (-pt 2)
    have e : inner ℝ ((Y : S2) : E3) ((-pt 2 : S2) : E3) = 1 := by
      change inner ℝ ((Y : S2) : E3) (-((pt 2 : S2) : E3)) = 1
      rw [inner_neg_right, real_inner_comm]
      linarith
    rw [e, sub_self] at hn
    have h0 : ‖((Y : S2) : E3) - ((-pt 2 : S2) : E3)‖ = 0 := by
      have := sq_nonneg ‖((Y : S2) : E3) - ((-pt 2 : S2) : E3)‖
      nlinarith [norm_nonneg (((Y : S2) : E3) - ((-pt 2 : S2) : E3))]
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-- **The margin of the glued map of type `11` read through `S_{a₁}` is positive.** -/
theorem p1cg11_margin_pos {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ)
    (ha₂ : a₂ ∈ t4kΛ) (η : Section E2 chain3.X) (y : S2) :
    0 < 1 + inner ℝ (p1lCen (y : E3))
      ((p1cgGl11 (ntExp ntCentre3 p1NLoc η) β a₁ a₂ ((p1tsS a₁).symm y) : S2) : E3) :=
  p1nfi_pos_of_ne (norm_p1lCen y) (norm_eq_of_mem_sphere _)
    (p1cg11_mem_img hβ ha₁ ha₂ η y)

/-! ## 2. The inverse from ambient data -/

section Amb

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {κ : p1Conf3} {r : ℝ} {hR : P1coRad C κ r}
  {hD : P1csgRad C r} {τ : Equiv.Perm (Fin 3)}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hC : p1cuOb C hβ hR τ ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦC" => p1cstT C h1 hL hβ hR hD τ hC (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)
set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)
set_option quotPrecheck false in
local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

open Classical in
/-- **The inverse** `z ↦ F(x(z))`, a point of the corner chart where `F(x(z))` lies in the cut
set. -/
def p1cfiG (q₀ : (ΦC).O) (p₀ : p1Conf3) (F : EX 0 → DC 0) (z : (Φs).O) : (ΦC).O :=
  if hz : F (p1nstX hr' hrR' h₂ p₀ z) ∈ p1cuO C hβ r then ULift.up ⟨_, hz⟩ else q₀

lemma p1cfiG_val {q₀ : (ΦC).O} {p₀ : p1Conf3} {F : EX 0 → DC 0} {z : (Φs).O}
    (hz : F (p1nstX hr' hrR' h₂ p₀ z) ∈ p1cuO C hβ r) :
    (p1cfiG hr' hrR' h₂ q₀ p₀ F z).down.1 = F (p1nstX hr' hrR' h₂ p₀ z) := by
  have e : p1cfiG hr' hrR' h₂ q₀ p₀ F z =
      (ULift.up ⟨_, hz⟩ : ULift.{1} (p1cuO C hβ r)) := dif_pos hz
  rw [e]

/-- **The inverse is sc-smooth on its domain.** -/
theorem p1cfi_isScSmoothOn (q₀ : (ΦC).O) (p₀ : p1Conf3) {O' : Set (EX 0)} (hO' : IsOpen O')
    {F : EX 0 → DC 0} (hF : IsScSmooth (E := EX) (F := DC) O' F)
    (hFO : ∀ x ∈ O', F x ∈ p1cuO C hβ r) :
    (Φs).P.IsScSmoothOn (ΦC).P (p1cfiG hr' hrR' h₂ q₀ p₀ F)
      (p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O') := by
  have hUo := isOpen_p1nfiDom hr' hrR' h₂ (haut := haut) p₀ hO'
  have hX : ContinuousOn (fun z : (Φs).O => p1nstX hr' hrR' h₂ p₀ z)
      (p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O') := by
    refine ContinuousOn.prodMk ?_ ?_
    · refine (continuousOn_extChartAt (I := p1I3) p₀).comp continuous_fst.continuousOn ?_
      intro z hz
      rw [extChartAt_source]
      exact hz.1
    · exact (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)).continuousOn
  have hcont : ContinuousOn (p1cfiG hr' hrR' h₂ q₀ p₀ F)
      (p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O') := by
    have hind : Topology.IsInducing
        (fun z : ULift.{1} (p1cuO C hβ r) => z.down.1) :=
      Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    refine hind.continuousOn_iff.2 ?_
    exact ((hF 0).continuousOn_base.comp hX fun z hz => hz.2).congr fun z hz =>
      p1cfiG_val hr' hrR' h₂ (hFO _ hz.2)
  refine MPolyfold.IsScSmoothOn.of_exists_charts hUo hcont fun x hx => ?_
  set φ₁ := manifoldChart p1I3 (Homeomorph.refl p1Conf3)
    (chartAt (ModelProd E2 (ModelProd E2 E2)) p₀)
  set φ₂ := saURetractChart (p1sm_isScRetract_ball hAs δs h0s hmonos r')
    ⟨0, Metric.mem_ball_self hr'⟩
  set φ := φ₁.prod φ₂
  set ψ := saURetractChart (p1cu_isScRetract C hβ r) (p1cuO0 C hβ hR.pos)
  set V : Set (Φs).O := p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O' ∩ φ.source
  have hVo : IsOpen V := hUo.inter φ.isOpen_source
  have hVφ : V ⊆ φ.source := inter_subset_right
  have hφ : (Φs).P.IsChart φ :=
    (isChart_manifoldChart_chartAt _ p₀).prod
      ((saUPolyR (p1sm_isScRetract_ball hAs δs h0s hmonos r')
        ⟨0, Metric.mem_ball_self hr'⟩).isChart_of_mem (mem_singleton _))
  have hψ : (ΦC).P.IsChart ψ := (ΦC).P.isChart_of_mem (mem_singleton _)
  refine ⟨φ, ψ, V, hφ, hψ, hVo, ⟨hx, hx.1, trivial⟩, fun p hp => ⟨hp.1, hp.2⟩,
    fun _ _ => mem_univ _, ?_⟩
  obtain ⟨W, hW, hWeq⟩ := φ.exists_isOpen_image_eq hVφ hVo
  have hO : IsOpen φ.model.O := by
    change IsOpen (φ₁.model.O ×ˢ φ₂.model.O)
    exact ((chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).isOpen_extend_target (I := p1I3)).prod
      Metric.isOpen_ball
  have hSo : IsOpen (φ '' V) := by rw [hWeq]; exact hO.inter hW
  have hC' : φ.model.C = univ := by
    change φ₁.model.C ×ˢ φ₂.model.C = univ
    exact univ_prod_univ
  have hR' : IsRelOpenInQuadrant φ.model.E univ (φ '' V) :=
    ⟨isPartialQuadrant_univ _, φ '' V, hSo, (inter_univ _).symm⟩
  have himg : φ '' V ⊆ O' := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp.1.2
  rw [hC']
  refine (isScSmoothRetractMap_iff_exists hR'.isScRetract).2
    ⟨fun _ _ => (p1cfiG hr' hrR' h₂ q₀ p₀ F _).down.2, ScRetraction.id hR',
      image_id _, ?_⟩
  refine IsScSmooth.congr hR'.isScDomain ?_ (hF.of_subset hR'.isScDomain himg)
  rintro _ ⟨p, hp, rfl⟩
  change F (φ p) = ψ (p1cfiG hr' hrR' h₂ q₀ p₀ F (φ.symm (φ p)))
  rw [φ.symm_apply_apply (hVφ hp)]
  change F (φ p) = (p1cfiG hr' hrR' h₂ q₀ p₀ F p).down.1
  exact (p1cfiG_val hr' hrR' h₂ (hFO _ hp.1.2)).symm

/-- **Ambient data of the inverse at `q₀`**: an open set `O'` of chart coordinates at
`p₀ = p(τ_C(q₀))` containing `x(τ_C(q₀))` and an sc-smooth `F : O' → O_C` with `F(x(z)) ↦ z`
under `τ_C` for the points `z` with `x(z) ∈ O'`. -/
def P1cfiAmb (q₀ : (ΦC).O) : Prop :=
  ∃ (O' : Set (EX 0)) (F : EX 0 → DC 0), IsOpen O' ∧
    p1nstX hr' hrR' h₂ (p1nstTau (ΦC) (Φs) q₀).1 (p1nstTau (ΦC) (Φs) q₀) ∈ O' ∧
    IsScSmooth (E := EX) (F := DC) O' F ∧
    ∃ hFO : ∀ x ∈ O', F x ∈ p1cuO C hβ r,
      ∀ z : (Φs).O, z.1 ∈ (chartAt (ModelProd E2 (ModelProd E2 E2))
          (p1nstTau (ΦC) (Φs) q₀).1).source →
        ∀ hz : p1nstX hr' hrR' h₂ (p1nstTau (ΦC) (Φs) q₀).1 z ∈ O',
        (ULift.up ⟨_, hFO _ hz⟩ : (ΦC).O) ∈ p1nstV (ΦC) (Φs) ∧
          p1nstTau (ΦC) (Φs) (ULift.up ⟨_, hFO _ hz⟩ : (ΦC).O) = z

/-- **`P1CSmInvLoc` from ambient data at every point of the overlap.** -/
theorem p1cst_invLoc_of_amb
    (H : ∀ q₀ ∈ p1nstV (ΦC) (Φs), P1cfiAmb hr' hrR' h₂ q₀) :
    P1CSmInvLoc C h1 hL hβ hR hD τ hC hr' hrR' h₂ (haut := haut) := by
  intro q₀ hq₀
  obtain ⟨O', F, hO', hx₀, hF, hFO, hinv⟩ := H q₀ hq₀
  set p₀ := (p1nstTau (ΦC) (Φs) q₀).1
  refine ⟨p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O',
    isOpen_p1nfiDom hr' hrR' h₂ (haut := haut) p₀ hO',
    ⟨mem_chart_source _ p₀, hx₀⟩, p1cfiG hr' hrR' h₂ q₀ p₀ F,
    p1cfi_isScSmoothOn hr' hrR' h₂ q₀ p₀ hO' hF hFO, fun z hz => ?_⟩
  have e : p1cfiG hr' hrR' h₂ q₀ p₀ F z = ULift.up ⟨_, hFO _ hz.2⟩ :=
    ULift.ext _ _ (Subtype.ext (p1cfiG_val hr' hrR' h₂ (hFO _ hz.2)))
  rw [e]
  exact hinv z hz.1 hz.2

end Amb

/-! ## 3. The margin near `x₀` -/

section Margin

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (τ : Equiv.Perm (Fin 3)) (c p₀ : p1Conf3)

set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)

/-- **The margin** `1 + ⟨c(y), T'_x(y)⟩` at the chart point `x = (w, ξ)`, parameters `α(x)`. -/
def p1cfiMg (α : EX 0 → ℂ × ℂ) (x : EX 0) (y : S2) : ℝ :=
  1 + inner ℝ (p1lCen (y : E3))
    ((p1cvTg τ c p₀ (α x).1 (α x).2 x.1 (p1H0Sec hAs δs h0s hmonos x.2.1) y : S2) : E3)

/-- **The margin is jointly continuous at `x₀`** for `α` continuous at `x₀` with values in
`t4kΛ × t4kΛ` near `x₀`. -/
theorem p1cfi_continuousAt_mg {α : EX 0 → ℂ × ℂ} {x₀ : EX 0} (hα : ContinuousAt α x₀)
    (hαΛ : ∀ᶠ x in 𝓝 x₀, α x ∈ p1cvΛ) (hw : x₀.1 ∈ (extChartAt p1I3 p₀).target) (y₀ : S2) :
    ContinuousAt (fun p : EX 0 × S2 => p1cfiMg hAs δs h0s hmonos τ c p₀ α p.1 p.2) (x₀, y₀) := by
  have hΛ : α x₀ ∈ p1cvΛ := hαΛ.self_of_nhds
  -- `Θ⁻¹`
  have hpr : ContinuousAt (fun p : EX 0 × S2 => (((α p.1).1, (α p.1).2, p.2) : ℂ × ℂ × S2))
      (x₀, y₀) :=
    ((continuous_fst.continuousAt.comp (hα.comp continuousAt_fst))).prodMk
      ((continuous_snd.continuousAt.comp (hα.comp continuousAt_fst)).prodMk continuousAt_snd)
  have hth : ContinuousAt (fun p : EX 0 × S2 => p1csThif τ ((α p.1).1, (α p.1).2, p.2))
      (x₀, y₀) :=
    ContinuousAt.comp (g := p1csThif τ) (x := (x₀, y₀))
      (contMDiffAt_p1csThif τ hΛ.1 hΛ.2 y₀).continuousAt hpr
  have hth' : ContinuousAt (fun p : EX 0 × S2 => p1csThi τ (α p.1).1 (α p.1).2 p.2)
      (x₀, y₀) := by
    refine hth.congr ?_
    filter_upwards [(continuousAt_fst (p := (x₀, y₀))).eventually hαΛ] with p hp
    exact (p1csThi_eq_f τ hp.1 _ p.2).symm
  -- `ex_id(ξ)`
  have hex : ContinuousAt (fun p : EX 0 × S2 =>
      p1SmEx (p1H0Sec hAs δs h0s hmonos p.1.2.1) (p1csThi τ (α p.1).1 (α p.1).2 p.2))
      (x₀, y₀) := by
    have hξ : Continuous fun p : EX 0 × S2 => (p.1.2.1 : (s2SecSc hAs δs h0s hmonos) 0) :=
      (continuous_subtype_val (p := fun x => x ∈ (p1H0Sub hAs δs h0s hmonos))).comp
        (continuous_snd.comp continuous_fst)
    exact ContinuousAt.comp (x := (x₀, y₀))
      (g := fun q : (s2SecSc hAs δs h0s hmonos) 0 × S2 =>
        p1SmEx (p1H0Sec hAs δs h0s hmonos q.1) q.2)
      (f := fun p : EX 0 × S2 =>
        ((p.1.2.1 : (s2SecSc hAs δs h0s hmonos) 0), p1csThi τ (α p.1).1 (α p.1).2 p.2))
      (p1nfi_continuous_ex hAs δs h0s hmonos).continuousAt (hξ.continuousAt.prodMk hth')
  -- `M_{p(w)}`
  have hcf : ContinuousAt (fun p : EX 0 × S2 => p1nsiCf p₀ p.1.1) (x₀, y₀) :=
    ContinuousAt.comp (x := (x₀, y₀)) (g := (extChartAt p1I3 p₀).symm)
      (f := fun p : EX 0 × S2 => p.1.1) (continuousAt_extChartAt_symm'' hw)
      (continuous_fst.comp continuous_fst).continuousAt
  have hM : ContinuousAt (fun p : EX 0 × S2 => p1Mob (p1nsiCf p₀ p.1.1)
      (p1SmEx (p1H0Sec hAs δs h0s hmonos p.1.2.1) (p1csThi τ (α p.1).1 (α p.1).2 p.2)))
      (x₀, y₀) := by
    have h0 : Continuous (fun q : p1Conf3 × S2 => p1Mob q.1 q.2) := contMDiff_p1Mob.continuous
    exact ContinuousAt.comp (x := (x₀, y₀)) (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
      (f := fun p : EX 0 × S2 => ((p1nsiCf p₀ p.1.1,
        p1SmEx (p1H0Sec hAs δs h0s hmonos p.1.2.1) (p1csThi τ (α p.1).1 (α p.1).2 p.2)) :
          p1Conf3 × S2))
      h0.continuousAt (hcf.prodMk hex)
  have hT : ContinuousAt (fun p : EX 0 × S2 => p1cvTg τ c p₀ (α p.1).1 (α p.1).2 p.1.1
      (p1H0Sec hAs δs h0s hmonos p.1.2.1) p.2) (x₀, y₀) :=
    ContinuousAt.comp (x := (x₀, y₀)) (g := p1MobInv c)
      (contMDiff_p1MobInv_left c).continuous.continuousAt hM
  have hcen : ContinuousAt (fun p : EX 0 × S2 => p1lCen ((p.2 : S2) : E3)) (x₀, y₀) :=
    ContinuousAt.comp (x := (x₀, y₀)) (g := p1lCen)
      (f := fun p : EX 0 × S2 => ((p.2 : S2) : E3)) (contDiffAt_p1lCen y₀).continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt
  have hT' : ContinuousAt (fun p : EX 0 × S2 => ((p1cvTg τ c p₀ (α p.1).1 (α p.1).2 p.1.1
      (p1H0Sec hAs δs h0s hmonos p.1.2.1) p.2 : S2) : E3)) (x₀, y₀) :=
    ContinuousAt.comp (x := (x₀, y₀)) (g := fun y : S2 => (y : E3))
      continuous_subtype_val.continuousAt hT
  unfold p1cfiMg
  exact ContinuousAt.add continuousAt_const (ContinuousAt.inner hcen hT')

/-- **The margin is at least `2m` near `x₀`**, uniformly in `y`, if it is positive at `x₀`. -/
theorem p1cfi_margin {α : EX 0 → ℂ × ℂ} {x₀ : EX 0} (hα : ContinuousAt α x₀)
    (hαΛ : ∀ᶠ x in 𝓝 x₀, α x ∈ p1cvΛ) (hw : x₀.1 ∈ (extChartAt p1I3 p₀).target)
    (hpos : ∀ y, 0 < p1cfiMg hAs δs h0s hmonos τ c p₀ α x₀ y) :
    ∃ m : ℝ, 0 < m ∧ ∃ N : Set (EX 0), IsOpen N ∧ x₀ ∈ N ∧
      ∀ x ∈ N, ∀ y, 2 * m ≤ p1cfiMg hAs δs h0s hmonos τ c p₀ α x y := by
  have hc0 : Continuous fun y => p1cfiMg hAs δs h0s hmonos τ c p₀ α x₀ y := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact (p1cfi_continuousAt_mg hAs δs h0s hmonos τ c p₀ hα hαΛ hw y).comp
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc0.continuousOn
  set m₀ := p1cfiMg hAs δs h0s hmonos τ c p₀ α x₀ y₁
  have hm₀ : 0 < m₀ := hpos y₁
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ (univ : Set S2),
      m₀ / 2 < p1cfiMg hAs δs h0s hmonos τ c p₀ α x y := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h := p1cfi_continuousAt_mg hAs δs h0s hmonos τ c p₀ hα hαΛ hw y
    refine h.eventually (lt_mem_nhds ?_)
    have := hy₁ (mem_univ y)
    change m₀ ≤ _ at this
    linarith
  obtain ⟨N, hNs, hNo, hx₀N⟩ := mem_nhds_iff.1 hev
  refine ⟨m₀ / 4, by positivity, N, hNo, hx₀N, fun x hx y => ?_⟩
  have := hNs hx y (mem_univ y)
  linarith

end Margin

end GWMemoir
