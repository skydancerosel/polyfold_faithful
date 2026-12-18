import GWMemoir.P1TSmInv7

/-!
# The inverse chart map `Ψ_sm → T`: from an ambient sc-smooth map to `P1TSmInvLoc`, and the margin

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`.

As for `N_s` (`GWMemoir.P1NSmInv21`), the inverse is built in the chart coordinates
`x = (ψ_{p₀}(p), ξ)` of `Ψ_sm` at `p₀`, as a map `F` from an open set `O'` into the ambient space
`(ℂ × ℂ^k) ⊕ E_c` of `T`, sc-smooth on `O'` with values in the cut set `O_T ∩ {|a| < ρ}`.  If `F`
inverts `τ` on the points with `x ∈ O'` (`P1tfiAmb`), `z ↦ F(x(z))` is sc-smooth on
`p1nfiDom p₀ O'` (`p1tfi_isScSmoothOn`), and **`p1tst_invLoc_of_amb`** gives `P1TSmInvLoc`.

**The margin** (`p1tfiMg`, `p1tfi_margin`): `1 + ⟨c(y), T'_x(y)⟩` for the target map
`T'_x = M_c⁻¹ M_{p(w)} ex_id(ξ) Θ_T(α(x))⁻¹` is jointly continuous and, if positive at `x₀`, at
least `2m > 0` near `x₀` uniformly in `y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Amb

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hβ : IsCutoff stdCutoff}
  {l : ℂ} {Λ₀ : Set ℂ} {hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}} {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  {hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r}
  {hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r}
  {hE : P1TripObjE0 C} {h1 : ∀ j, (ntA2 C).s0 j = 1} {hΛo : IsOpen Λ₀} {hκ : κ₀ ∈ Λ₀}
  {hρ : 0 < ρ}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hT : p1t1Ob C hle hβ hΛ κ₀ ρ hR ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦT" => p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)
set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)
set_option quotPrecheck false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

open Classical in
/-- **The inverse** `z ↦ F(x(z))`, a point of `T` where `F(x(z))` lies in the cut set. -/
def p1tfiG (q₀ : (ΦT).O) (p₀ : p1Conf3) (F : EX 0 → ET 0) (z : (Φs).O) : (ΦT).O :=
  if hz : F (p1nstX hr' hrR' h₂ p₀ z) ∈ p1t1O C hβ Λ₀ κ₀ r ρ then ULift.up ⟨_, hz⟩ else q₀

lemma p1tfiG_val {q₀ : (ΦT).O} {p₀ : p1Conf3} {F : EX 0 → ET 0} {z : (Φs).O}
    (hz : F (p1nstX hr' hrR' h₂ p₀ z) ∈ p1t1O C hβ Λ₀ κ₀ r ρ) :
    (p1tfiG hr' hrR' h₂ q₀ p₀ F z).down.1 = F (p1nstX hr' hrR' h₂ p₀ z) := by
  have e : p1tfiG hr' hrR' h₂ q₀ p₀ F z =
      (ULift.up ⟨_, hz⟩ : ULift.{1} (p1t1O C hβ Λ₀ κ₀ r ρ)) := dif_pos hz
  rw [e]

/-- **The inverse is sc-smooth on its domain.** -/
theorem p1tfi_isScSmoothOn (q₀ : (ΦT).O) (p₀ : p1Conf3) {O' : Set (EX 0)} (hO' : IsOpen O')
    {F : EX 0 → ET 0} (hF : IsScSmooth (E := EX) (F := ET) O' F)
    (hFO : ∀ x ∈ O', F x ∈ p1t1O C hβ Λ₀ κ₀ r ρ) :
    (Φs).P.IsScSmoothOn (ΦT).P (p1tfiG hr' hrR' h₂ q₀ p₀ F)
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
  have hcont : ContinuousOn (p1tfiG hr' hrR' h₂ q₀ p₀ F)
      (p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O') := by
    have hind : Topology.IsInducing
        (fun z : ULift.{1} (p1t1O C hβ Λ₀ κ₀ r ρ) => z.down.1) :=
      Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    refine hind.continuousOn_iff.2 ?_
    exact ((hF 0).continuousOn_base.comp hX fun z hz => hz.2).congr fun z hz =>
      p1tfiG_val hr' hrR' h₂ (hFO _ hz.2)
  refine MPolyfold.IsScSmoothOn.of_exists_charts hUo hcont fun x hx => ?_
  set φ₁ := manifoldChart p1I3 (Homeomorph.refl p1Conf3)
    (chartAt (ModelProd E2 (ModelProd E2 E2)) p₀)
  set φ₂ := saURetractChart (p1sm_isScRetract_ball hAs δs h0s hmonos r')
    ⟨0, Metric.mem_ball_self hr'⟩
  set φ := φ₁.prod φ₂
  set ψ := saURetractChart (p1t1_isScRetract C hβ hΛo κ₀ r ρ) (p1t1O0 C hβ hκ hR.pos hρ)
  set V : Set (Φs).O := p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O' ∩ φ.source
  have hVo : IsOpen V := hUo.inter φ.isOpen_source
  have hVφ : V ⊆ φ.source := inter_subset_right
  have hφ : (Φs).P.IsChart φ :=
    (isChart_manifoldChart_chartAt _ p₀).prod
      ((saUPolyR (p1sm_isScRetract_ball hAs δs h0s hmonos r')
        ⟨0, Metric.mem_ball_self hr'⟩).isChart_of_mem (mem_singleton _))
  have hψ : (ΦT).P.IsChart ψ := (ΦT).P.isChart_of_mem (mem_singleton _)
  refine ⟨φ, ψ, V, hφ, hψ, hVo, ⟨hx, hx.1, trivial⟩, fun p hp => ⟨hp.1, hp.2⟩,
    fun _ _ => mem_univ _, ?_⟩
  obtain ⟨W, hW, hWeq⟩ := φ.exists_isOpen_image_eq hVφ hVo
  have hO : IsOpen φ.model.O := by
    change IsOpen (φ₁.model.O ×ˢ φ₂.model.O)
    exact ((chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).isOpen_extend_target (I := p1I3)).prod
      Metric.isOpen_ball
  have hSo : IsOpen (φ '' V) := by rw [hWeq]; exact hO.inter hW
  have hC : φ.model.C = univ := by
    change φ₁.model.C ×ˢ φ₂.model.C = univ
    exact univ_prod_univ
  have hR' : IsRelOpenInQuadrant φ.model.E univ (φ '' V) :=
    ⟨isPartialQuadrant_univ _, φ '' V, hSo, (inter_univ _).symm⟩
  have himg : φ '' V ⊆ O' := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp.1.2
  rw [hC]
  refine (isScSmoothRetractMap_iff_exists hR'.isScRetract).2
    ⟨fun _ _ => (p1tfiG hr' hrR' h₂ q₀ p₀ F _).down.2, ScRetraction.id hR',
      image_id _, ?_⟩
  refine IsScSmooth.congr hR'.isScDomain ?_ (hF.of_subset hR'.isScDomain himg)
  rintro _ ⟨p, hp, rfl⟩
  change F (φ p) = ψ (p1tfiG hr' hrR' h₂ q₀ p₀ F (φ.symm (φ p)))
  rw [φ.symm_apply_apply (hVφ hp)]
  change F (φ p) = (p1tfiG hr' hrR' h₂ q₀ p₀ F p).down.1
  exact (p1tfiG_val hr' hrR' h₂ (hFO _ hp.1.2)).symm

/-- **Ambient data of the inverse at `q₀`**: an open set `O'` of chart coordinates at
`p₀ = p(τ(q₀))` containing `x(τ(q₀))` and an sc-smooth `F : O' → O_T ∩ {|a| < ρ}` with
`F(x(z)) ↦ z` under `τ` for the points `z` with `x(z) ∈ O'`. -/
def P1tfiAmb (q₀ : (ΦT).O) : Prop :=
  ∃ (O' : Set (EX 0)) (F : EX 0 → ET 0), IsOpen O' ∧
    p1nstX hr' hrR' h₂ (p1nstTau (ΦT) (Φs) q₀).1 (p1nstTau (ΦT) (Φs) q₀) ∈ O' ∧
    IsScSmooth (E := EX) (F := ET) O' F ∧
    ∃ hFO : ∀ x ∈ O', F x ∈ p1t1O C hβ Λ₀ κ₀ r ρ,
      ∀ z : (Φs).O, z.1 ∈ (chartAt (ModelProd E2 (ModelProd E2 E2))
          (p1nstTau (ΦT) (Φs) q₀).1).source →
        ∀ hz : p1nstX hr' hrR' h₂ (p1nstTau (ΦT) (Φs) q₀).1 z ∈ O',
        (ULift.up ⟨_, hFO _ hz⟩ : (ΦT).O) ∈ p1nstV (ΦT) (Φs) ∧
          p1nstTau (ΦT) (Φs) (ULift.up ⟨_, hFO _ hz⟩ : (ΦT).O) = z

/-- **`P1TSmInvLoc` from ambient data at every point of the overlap.** -/
theorem p1tst_invLoc_of_amb
    (H : ∀ q₀ ∈ p1nstV (ΦT) (Φs), P1tfiAmb hr' hrR' h₂ q₀) :
    P1TSmInvLoc C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT hr' hrR' h₂ (haut := haut) := by
  intro q₀ hq₀
  obtain ⟨O', F, hO', hx₀, hF, hFO, hinv⟩ := H q₀ hq₀
  set p₀ := (p1nstTau (ΦT) (Φs) q₀).1
  refine ⟨p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O',
    isOpen_p1nfiDom hr' hrR' h₂ (haut := haut) p₀ hO',
    ⟨mem_chart_source _ p₀, hx₀⟩, p1tfiG hr' hrR' h₂ q₀ p₀ F,
    p1tfi_isScSmoothOn hr' hrR' h₂ q₀ p₀ hO' hF hFO, fun z hz => ?_⟩
  have e : p1tfiG hr' hrR' h₂ q₀ p₀ F z = ULift.up ⟨_, hFO _ hz.2⟩ :=
    ULift.ext _ _ (Subtype.ext (p1tfiG_val hr' hrR' h₂ (hFO _ hz.2)))
  rw [e]
  exact hinv z hz.1 hz.2

end Amb

/-! ## The margin near `x₀` -/

section Margin

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (l : ℂ) (c p₀ : p1Conf3)

set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)

/-- **The margin** `1 + ⟨c(y), T'_x(y)⟩` at the chart point `x = (w, ξ)`, parameters `α(x)`. -/
def p1tfiMg (α : EX 0 → ℂ × ℂ) (x : EX 0) (y : S2) : ℝ :=
  1 + inner ℝ (p1lCen (y : E3))
    ((p1tvTg l c p₀ (α x).1 (α x).2 x.1 (p1H0Sec hAs δs h0s hmonos x.2.1) y : S2) : E3)

/-- **The margin is jointly continuous at `x₀`** for `α` continuous at `x₀` with values in
`p1tvΛ λ` near `x₀`. -/
theorem p1tfi_continuousAt_mg {α : EX 0 → ℂ × ℂ} {x₀ : EX 0} (hα : ContinuousAt α x₀)
    (hαΛ : ∀ᶠ x in 𝓝 x₀, α x ∈ p1tvΛ l) (hw : x₀.1 ∈ (extChartAt p1I3 p₀).target) (y₀ : S2) :
    ContinuousAt (fun p : EX 0 × S2 => p1tfiMg hAs δs h0s hmonos l c p₀ α p.1 p.2) (x₀, y₀) := by
  have hΛ : α x₀ ∈ p1tvΛ l := hαΛ.self_of_nhds
  -- `Θ⁻¹`
  have hpr : ContinuousAt (fun p : EX 0 × S2 => (((α p.1).1, (α p.1).2, p.2) : ℂ × ℂ × S2))
      (x₀, y₀) :=
    ((continuous_fst.continuousAt.comp (hα.comp continuousAt_fst))).prodMk
      ((continuous_snd.continuousAt.comp (hα.comp continuousAt_fst)).prodMk continuousAt_snd)
  have hth : ContinuousAt (fun p : EX 0 × S2 => p1tsThif l ((α p.1).1, (α p.1).2, p.2))
      (x₀, y₀) :=
    ContinuousAt.comp (g := p1tsThif l) (x := (x₀, y₀))
      (contMDiffAt_p1tsThif l hΛ.1 hΛ.2 y₀).continuousAt hpr
  have hth' : ContinuousAt (fun p : EX 0 × S2 => p1tsThi l (α p.1).1 (α p.1).2 p.2) (x₀, y₀) := by
    refine hth.congr ?_
    filter_upwards [(continuousAt_fst (p := (x₀, y₀))).eventually hαΛ] with p hp
    exact (p1tsThi_eq_f l hp.1 _ p.2).symm
  -- `ex_id(ξ)`
  have hex : ContinuousAt (fun p : EX 0 × S2 =>
      p1SmEx (p1H0Sec hAs δs h0s hmonos p.1.2.1) (p1tsThi l (α p.1).1 (α p.1).2 p.2)) (x₀, y₀) := by
    have hξ : Continuous fun p : EX 0 × S2 => (p.1.2.1 : (s2SecSc hAs δs h0s hmonos) 0) :=
      (continuous_subtype_val (p := fun x => x ∈ (p1H0Sub hAs δs h0s hmonos))).comp
        (continuous_snd.comp continuous_fst)
    exact ContinuousAt.comp (x := (x₀, y₀))
      (g := fun q : (s2SecSc hAs δs h0s hmonos) 0 × S2 =>
        p1SmEx (p1H0Sec hAs δs h0s hmonos q.1) q.2)
      (f := fun p : EX 0 × S2 =>
        ((p.1.2.1 : (s2SecSc hAs δs h0s hmonos) 0), p1tsThi l (α p.1).1 (α p.1).2 p.2))
      (p1nfi_continuous_ex hAs δs h0s hmonos).continuousAt (hξ.continuousAt.prodMk hth')
  -- `M_{p(w)}`
  have hcf : ContinuousAt (fun p : EX 0 × S2 => p1nsiCf p₀ p.1.1) (x₀, y₀) :=
    ContinuousAt.comp (x := (x₀, y₀)) (g := (extChartAt p1I3 p₀).symm)
      (f := fun p : EX 0 × S2 => p.1.1) (continuousAt_extChartAt_symm'' hw)
      (continuous_fst.comp continuous_fst).continuousAt
  have hM : ContinuousAt (fun p : EX 0 × S2 => p1Mob (p1nsiCf p₀ p.1.1)
      (p1SmEx (p1H0Sec hAs δs h0s hmonos p.1.2.1) (p1tsThi l (α p.1).1 (α p.1).2 p.2)))
      (x₀, y₀) := by
    have h0 : Continuous (fun q : p1Conf3 × S2 => p1Mob q.1 q.2) := contMDiff_p1Mob.continuous
    exact ContinuousAt.comp (x := (x₀, y₀)) (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
      (f := fun p : EX 0 × S2 => ((p1nsiCf p₀ p.1.1,
        p1SmEx (p1H0Sec hAs δs h0s hmonos p.1.2.1) (p1tsThi l (α p.1).1 (α p.1).2 p.2)) :
          p1Conf3 × S2))
      h0.continuousAt (hcf.prodMk hex)
  have hT : ContinuousAt (fun p : EX 0 × S2 => p1tvTg l c p₀ (α p.1).1 (α p.1).2 p.1.1
      (p1H0Sec hAs δs h0s hmonos p.1.2.1) p.2) (x₀, y₀) :=
    ContinuousAt.comp (x := (x₀, y₀)) (g := p1MobInv c)
      (contMDiff_p1MobInv_left c).continuous.continuousAt hM
  have hcen : ContinuousAt (fun p : EX 0 × S2 => p1lCen ((p.2 : S2) : E3)) (x₀, y₀) :=
    ContinuousAt.comp (x := (x₀, y₀)) (g := p1lCen)
      (f := fun p : EX 0 × S2 => ((p.2 : S2) : E3)) (contDiffAt_p1lCen y₀).continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt
  have hT' : ContinuousAt (fun p : EX 0 × S2 => ((p1tvTg l c p₀ (α p.1).1 (α p.1).2 p.1.1
      (p1H0Sec hAs δs h0s hmonos p.1.2.1) p.2 : S2) : E3)) (x₀, y₀) :=
    ContinuousAt.comp (x := (x₀, y₀)) (g := fun y : S2 => (y : E3))
      continuous_subtype_val.continuousAt hT
  unfold p1tfiMg
  exact ContinuousAt.add continuousAt_const (ContinuousAt.inner hcen hT')

/-- **The margin is at least `2m` near `x₀`**, uniformly in `y`, if it is positive at `x₀`. -/
theorem p1tfi_margin {α : EX 0 → ℂ × ℂ} {x₀ : EX 0} (hα : ContinuousAt α x₀)
    (hαΛ : ∀ᶠ x in 𝓝 x₀, α x ∈ p1tvΛ l) (hw : x₀.1 ∈ (extChartAt p1I3 p₀).target)
    (hpos : ∀ y, 0 < p1tfiMg hAs δs h0s hmonos l c p₀ α x₀ y) :
    ∃ m : ℝ, 0 < m ∧ ∃ N : Set (EX 0), IsOpen N ∧ x₀ ∈ N ∧
      ∀ x ∈ N, ∀ y, 2 * m ≤ p1tfiMg hAs δs h0s hmonos l c p₀ α x y := by
  have hc0 : Continuous fun y => p1tfiMg hAs δs h0s hmonos l c p₀ α x₀ y := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact (p1tfi_continuousAt_mg hAs δs h0s hmonos l c p₀ hα hαΛ hw y).comp
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc0.continuousOn
  set m₀ := p1tfiMg hAs δs h0s hmonos l c p₀ α x₀ y₁
  have hm₀ : 0 < m₀ := hpos y₁
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ (univ : Set S2),
      m₀ / 2 < p1tfiMg hAs δs h0s hmonos l c p₀ α x y := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h := p1tfi_continuousAt_mg hAs δs h0s hmonos l c p₀ hα hαΛ hw y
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
