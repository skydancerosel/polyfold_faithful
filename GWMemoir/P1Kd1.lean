import GWMemoir.P1Kb4
import GWMemoir.P1Ka6
import GWMemoir.P1Hz7
import GWMemoir.P1Hv8
import GWMemoir.P1BunV10
import GWMemoir.P1OrjL5

/-!
# The chart without twist on the chain of three spheres, with its forms, at objects without nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, Theorem 2.55 and
Proposition 3.39 (p. 98).

For a chart at a twisted centre on the chain `A – B – C` the chart without twist with the same tree
chart, the same parameters and the same labels is considered at the points with `a₁, a₂ ≠ 0`.

* `P1kdRad`: the bound of the radius, `P1hvRad` and the bound under which the sections of the chart
  stay in the hemispheres; `p1kd_exists_rad`: it holds for all small radii;
* `p1kdOb₀`, `p1kdRp₀`: the objects of the chart without twist and the relation "the vector `v` of
  the fibre represents the form `ζ`"; `p1kdOb₀_eq`, `p1kdRp₀_iff`: their form at `a₁, a₂ ≠ 0`;
* **`p1kd_pt`**: the data `P1bvgPt` of a point with `a₁, a₂ ≠ 0`;
* **`p1kd_loc`**, `p1kd_sec`: the fibre maps between the chart and the forms along a map near a
  holomorphic diffeomorphism.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The bound of the radius -/

section Rad

variable (C : NTChart chain3 ntCentre3)

/-- **The bound of the radius** for the comparison of the bundles at objects without nodes. -/
structure P1kdRad (r : ℝ) : Prop where
  rad : P1hvRad C r
  hemi : ∀ u : (ntEuSc C) 0, ‖u‖ < r → ∀ a₂ : ℂ,
    P1bvgClose (p1NPre p1NLoc (p1bvcEta a₂ (ntKEta C u)))

variable {C}

lemma P1kdRad.mono {r r' : ℝ} (h : P1kdRad C r) (hr : r' ≤ r) : P1kdRad C r' :=
  ⟨h.rad.mono hr, fun u hu => h.hemi u (hu.trans_le hr)⟩

/-- **The bound holds for all small radii.** -/
theorem p1kd_exists_rad (hL : C.L = p1NLoc)
    (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) : ∃ r > 0, P1kdRad C r := by
  obtain ⟨r₁, hr₁, H₁⟩ := p1hv8_exists_rad hL hσ
  obtain ⟨r₂, hr₂, H₂⟩ := p1bvg_exists_radC C
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, H₁.mono (min_le_left _ _),
    fun u hu => H₂ u (hu.trans_le (min_le_right _ _))⟩

end Rad

/-! ## 2. Equal stable maps -/

section Eq

lemma p1kd_forget_congr {m k : ℕ} {d : ℝ} {lab : Fin k ↪ Fin m} {α α₀ : StableMap omS2 m 3 d}
    (h : α = α₀) (hs : ∀ x, (α.dom.forgetMarked lab).IsUnstableComponent x →
      0 < α.dom.area omS2 α.u x)
    (hs₀ : ∀ x, (α₀.dom.forgetMarked lab).IsUnstableComponent x →
      0 < α₀.dom.area omS2 α₀.u x) : α.forgetMarked lab hs = α₀.forgetMarked lab hs₀ := by
  subst h; rfl

/-- Forms on equal stable maps correspond to each other. -/
lemma p1kd_exists_heq {m : ℕ} {d : ℝ} {α α₀ : StableMap omS2 m 3 d} (h : α = α₀)
    (ζ : Form E2 α.dom) : ∃ ζ₀ : Form E2 α₀.dom, HEq ζ ζ₀ := by subst h; exact ⟨ζ, HEq.rfl⟩

/-- Pull-back of forms and maps along equal stable maps. -/
lemma p1kd_pull {m n : ℕ} {d : ℝ} {α α₀ : StableMap omS2 m 3 d} (h : α = α₀)
    {Y : NodalSurface m} (φ : α.dom.Iso Y) : ∃ φ₀ : α₀.dom.Iso Y,
      (∀ y, α.u (φ.symm.φ y) = α₀.u (φ₀.symm.φ y)) ∧
      ∀ (ζ : Form E2 α.dom) (ζ₀ : Form E2 α₀.dom), HEq ζ ζ₀ →
        φ.symm.pullbackForm ζ = φ₀.symm.pullbackForm ζ₀ := by
  subst h; exact ⟨φ, fun _ => rfl, fun ζ ζ₀ e => by cases eq_of_heq e; rfl⟩

end Eq

section Chart

variable {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {D : P1hhDat} (h : P1hhOK C D)

local notation "β₀" => isCutoff_stdCutoff
local notation "ET" => parDom (ℂ × ℂ) (ntEuSc C)
local notation "OC" => p1hhO C isCutoff_stdCutoff D
local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C)

include h in
lemma p1kd_coRad : P1coRad C p1Std D.r := by obtain ⟨_, _, _, H⟩ := h; exact H.rad

/-- **The object of the chart without twist.** -/
def p1kdOb₀ (q : OC) : StableMap omS2 3 3 (C.δ 0) :=
  p1CObjF (p1kd_coRad h) β₀ (p1cuPt (p1hhOld q)) D.lab

/-- The relation of a vector `w` with a form on the sphere along the glued map of type `11`. -/
def p1kdG11 (C : NTChart chain3 ntCentre3) {a₁ a₂ : ℂ} (h₁ : a₁ ∈ t4kΛ) (h₂ : a₂ ∈ t4kΛ)
    (η : Section E2 chain3.X) (κ : p1Conf3) (ζ : Form E2 sphere3) (w : (ntFib C) 0) : Prop :=
  P1bvcAnti κ a₁ a₂ η ζ ∧ p1bvgRpC C (p1byB11 (p1bvC_isUnit η) h₁ h₂
    (p1byDi (X := sphere3) (p1MobAut κ) (p1cgGl11 (p1byU η) stdCutoff a₁ a₂) ζ)) w

/-- **The forms of the chart without twist** at the points with `a₁, a₂ ≠ 0`. -/
def p1kdRp₀ (q : OC) (v : p1fLU (ΦC) q.1.1) (ζ : Form E2 (p1kdOb₀ h q).dom) : Prop :=
  ∀ (h₁ : q.1.1.1 ∈ t4kΛ) (h₂ : q.1.1.2 ∈ t4kΛ) (ζ₀ : Form E2 sphere3), HEq ζ ζ₀ →
    p1kdG11 C h₁ h₂ (ntKEta C q.1.2) p1Std ζ₀ v.1.down

section Pt

variable (q : p1hhO C isCutoff_stdCutoff D) (h₁ : q.1.1.1 ∈ t4kΛ) (h₂ : q.1.1.2 ∈ t4kΛ)

/-- The object of type `11` without twist, with the slice points. -/
abbrev p1kdOb₁ : StableMap omS2 5 3 (C.δ 0) :=
  p1CObj11 ((p1kd_coRad h).adm _ (p1hh_norm_lt q)) β₀ p1Std h₁.1 h₁.2 h₂.1 h₂.2

lemma p1kdOb₁_stable : ∀ y, ((p1kdOb₁ h q h₁ h₂).dom.forgetMarked
      (p1cdLab D.lab)).IsUnstableComponent y →
    0 < (p1kdOb₁ h q h₁ h₂).dom.area omS2 (p1kdOb₁ h q h₁ h₂).u y :=
  p1CObj11_forget _ _ _ _ _ _ _ _

/-- **The object without twist at `a₁, a₂ ≠ 0`.** -/
theorem p1kdOb₀_eq : p1kdOb₀ h q = (p1kdOb₁ h q h₁ h₂).forgetMarked (p1cdLab D.lab)
    (p1kdOb₁_stable h q h₁ h₂) :=
  p1kd_forget_congr (p1CObj_of_11 _ _ _ h₁.1 h₂.1) _ _

/-- **The forms without twist at `a₁, a₂ ≠ 0`.** -/
theorem p1kdRp₀_iff (v : p1fLU (ΦC) q.1.1) {ζ : Form E2 (p1kdOb₀ h q).dom} {ζ₀ : Form E2 sphere3}
    (hz : HEq ζ ζ₀) : p1kdRp₀ h q v ζ ↔
      p1kdG11 C h₁ h₂ (ntKEta C q.1.2) p1Std ζ₀ v.1.down :=
  ⟨fun H => H h₁ h₂ ζ₀ hz, fun H _ _ ζ' hz' => eq_of_heq (hz.symm.trans hz') ▸ H⟩

/-- The identification of the domain is `M_{W(a₂)}⁻¹`. -/
lemma p1kd_iso (φ : ((p1kdOb₁ h q h₁ h₂).forgetMarked (p1cdLab D.lab)
      (p1kdOb₁_stable h q h₁ h₂)).dom.Iso sphere3) (y : S2) :
    φ.symm.φ y = p1bvWC D.lab q.1.1.2 y := by
  set M := p1bvWC D.lab q.1.1.2 with hM
  refine p1bvg_symm_eq φ (fun y => M y) (fun y => ?_) y
  have k := p1nst_domIso_apply
    (w := p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) ∘ p1cdLab D.lab)
    (hw := (p1cdW_injective (p1cdPar_c h₁.1 h₁.2) (p1cdPar_c h₂.1 h₂.2)).comp
      (p1cdLab D.lab).injective)
    (p1cstW D.lab h₁.1 h₁.2 h₂.1 h₂.2) (p1Pt_p1cstWc _ _ _) φ (M y)
  refine k.trans ?_
  have e : M y = p1Mob (p1cstW D.lab h₁.1 h₁.2 h₂.1 h₂.2) y :=
    congrArg (fun W : p1Conf3 => p1Mob W y) (p1cstW_eq_csW D.lab h₁.1 h₁.2 h₂.1 h₂.2).symm
  rw [e]
  exact p1MobInv_p1Mob _ _

lemma p1kd_dom₁ : Nonempty (((p1kdOb₁ h q h₁ h₂).forgetMarked (p1cdLab D.lab)
      (p1kdOb₁_stable h q h₁ h₂)).dom.Iso sphere3) :=
  ⟨p1nstDomIso (w := p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) ∘ p1cdLab D.lab)
    (hw := (p1cdW_injective (p1cdPar_c h₁.1 h₁.2) (p1cdPar_c h₂.1 h₂.2)).comp
      (p1cdLab D.lab).injective)
    (p1cstW D.lab h₁.1 h₁.2 h₂.1 h₂.2) (p1Pt_p1cstWc _ _ _)⟩

include hL in
lemma p1kd_u₁ : (p1kdOb₁ h q h₁ h₂).u = (p1MobAut p1Std).φ ∘
    p1cgGl11 (p1byU (ntKEta C q.1.2)) stdCutoff q.1.1.1 q.1.1.2 :=
  congrArg (fun L => p1CMap11 L p1Std stdCutoff q.1.1.1 q.1.1.2 (ntKEta C q.1.2)) hL

include h1 h₁ h₂ in
/-- `B₁₁ H₁₁ F` represents `ρ_a w` when `F` represents `w`. -/
lemma p1kd_rho {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y))
    {F : Form E2 chain3.X} {w : (ntFib C) 0} (hw : p1bvgRpC C F w) :
    p1bvgRpC C (p1byB11 hη h₁ h₂ (p1byH11 hη h₁ h₂ F)) ((ΦC).P q.1.1 0 w : (ntFib C) 0) := by
  have hp : ‖p1bcℓ q.1.1‖ < ntSpA1 C := by
    rw [p1bcℓ_norm]; exact ((p1cuO_mem_iff C β₀).1 q.2.1).1
  have hp' : ∀ i, ‖p1bcℓ q.1.1 i‖ < 1 / 2 := fun i => by
    rcases p1bw9_fin2 i with rfl | rfl
    · exact h₁.2
    · exact h₂.2
  have h := p1by_rho_rep C h1 hp hp' hw
  have e : F - p1byTau (p1bcℓ q.1.1) F = p1byB11 hη h₁ h₂ (p1byH11 hη h₁ h₂ F) := by
    rw [p1by_BH11]
    have e' : p1byTau (p1bcℓ q.1.1) F = p1byTau0 q.1.1.1 F + p1byTau1 q.1.1.2 F := by
      unfold p1byTau
      rw [if_neg (show p1bcℓ q.1.1 p1ccrMG ≠ 0 from h₁.1),
        if_neg (show p1bcℓ q.1.1 p1ccrGG ≠ 0 from h₂.1)]
      rfl
    rw [e', sub_sub]
  rw [e] at h
  exact h

include h1 hL h₁ h₂ in
/-- **The data of a point of the chart without twist with both gluing parameters `≠ 0`.** -/
theorem p1kd_pt : ∃ E Fm An₀, P1bvgPt (X := chain3.X) (Y := ntFib C) (p1bvgRpC C)
    (IsAntiOff jStd chain3.X ntCentre3.fold) (p1bvcDn q.1.1.2) (p1bvcUp q.1.1.2)
    (fun w => (ΦC).P q.1.1 0 w) p1Std q.1.1.1 (p1bvThC D.lab q.1.1.1 q.1.1.2)
    (p1bvcEta q.1.1.2 (ntKEta C q.1.2)) (p1kdOb₀ h q)
    (fun v : p1fLU (ΦC) q.1.1 => (v.1.down : (ntFib C) 0)) (p1kdRp₀ h q) E Fm An₀ := by
  have hob := p1kdOb₀_eq h q h₁ h₂
  have hW : P1BvgHol (p1bvWC D.lab q.1.1.2) := p1bv_holo_aut _
  have hU := p1kd_u₁ hL h q h₁ h₂
  have hdom : Nonempty ((p1kdOb₀ h q).dom.Iso sphere3) := by
    rw [hob]; exact p1kd_dom₁ h q h₁ h₂
  have hu : ∀ (φ : (p1kdOb₀ h q).dom.Iso sphere3) (y : S2), (p1kdOb₀ h q).u (φ.symm.φ y) =
      p1Mob p1Std (p1cgGl11 (p1byU (ntKEta C q.1.2)) stdCutoff q.1.1.1 q.1.1.2
        (p1bvWC D.lab q.1.1.2 y)) := fun φ y => by
    obtain ⟨φ₀, k, -⟩ := p1kd_pull (n := 0) hob φ
    exact (k y).trans ((congrArg _ (p1kd_iso h q h₁ h₂ φ₀ y)).trans (congrFun hU _))
  have hp : ∀ (φ : (p1kdOb₀ h q).dom.Iso sphere3) (ζ : Form E2 (p1kdOb₀ h q).dom)
      (ζ₀ : Form E2 sphere3), HEq ζ ζ₀ →
      (φ.symm.pullbackForm ζ : Form E2 sphere3) = zwPull (p1bvWC D.lab q.1.1.2) ζ₀ :=
    fun φ ζ ζ₀ e => by
      obtain ⟨φ₀, -, k⟩ := p1kd_pull (n := 0) hob φ
      exact (k ζ ζ₀ e).trans (p1bvg_pull_eq (p1kd_iso h q h₁ h₂ φ₀) ζ₀)
  refine ⟨_, _, _, p1bvg_pt_two C h₁ h₂ (p1bvC_isUnit _) hW hdom hu (fun φ v ζ hv => ?_)
    (fun φ v ζ hz hv => ?_) fun F w hw => p1kd_rho h1 q h₁ h₂ _ hw⟩
  · obtain ⟨ζ₀, e⟩ := p1kd_exists_heq hob ζ
    have k := (p1kdRp₀_iff h q h₁ h₂ v (ζ₀ := ζ₀) e).1 hv
    exact ⟨ζ₀, k.1, k.2, hp φ ζ ζ₀ e⟩
  · obtain ⟨ζ₀, e⟩ := p1kd_exists_heq hob ζ
    have e' := hp φ ζ ζ₀ e
    have hz₀ : P1bvcAnti p1Std q.1.1.1 q.1.1.2 (ntKEta C q.1.2) ζ₀ :=
      p1bvg_anti_of_pull hW e' fun y => by
        have k := hz y
        rw [hu φ y] at k
        exact k
    exact (p1kdRp₀_iff h q h₁ h₂ v (ζ₀ := ζ₀) e).2 ⟨hz₀, hv _ hz₀ e'.symm⟩

end Pt

/-! ## 3. The fibre maps along a map near a holomorphic diffeomorphism -/

include hL in
/-- The glued point of the chart without twist. -/
lemma p1kd_T (τ : Equiv.Perm (Fin 3)) (c' : p1Conf3) {u : ET 0} (hu : u.1 ∈ t4kΛ ×ˢ t4kΛ)
    (z : S2) : p1g49Tx C τ c' u z =
      p1Mob c' (p1bu1G u.1.1 (p1bvcEta u.1.2 (ntKEta C u.2)) (p1bvThC τ u.1.1 u.1.2 z)) := by
  rw [p1g51_Tx_eq C τ c' hL hu z]
  have e1 : p1bu1G u.1.1 (p1bvcEta u.1.2 (ntKEta C u.2)) (p1bvThC τ u.1.1 u.1.2 z) =
      p1cgGl11 (p1byU (ntKEta C u.2)) stdCutoff u.1.1 u.1.2 (p1csTh τ u.1.2 z) := by
    change p1bu1G u.1.1 (p1bvcEta u.1.2 (ntKEta C u.2)) (p1tsS u.1.1 (p1bvWC τ u.1.2 z)) = _
    rw [p1bvc_S_eq hu.1]
    exact p1bvc_gl _ hu.1 hu.2 _
  rw [e1]
  change p1Mob c' (p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C u.2)) stdCutoff u.1.1 u.1.2 _) = _
  rw [hL]
  rfl

/-- The objects of the chart without twist, over the retract. -/
abbrev p1kdObU (y : ULift.{1} OC) : StableMap omS2 3 3 (C.δ 0) := p1kdOb₀ h y.down

/-- The forms of the chart without twist, over the retract. -/
abbrev p1kdRpU (y : ULift.{1} OC) (v : p1fLU (ΦC) y.down.1.1) (ζ : Form E2 (p1kdObU h y).dom) :
    Prop := p1kdRp₀ h y.down v ζ

variable (x : ULift.{1} (p1hhO C isCutoff_stdCutoff D)) (g₁ : x.down.1.1.1 ≠ 0) (g₂ : x.down.1.1.2 ≠ 0)

include h1 hL g₁ g₂ in
/-- **The point lies near a holomorphic diffeomorphism.** -/
theorem p1kd_near (hr : P1kdRad C D.r) : P1bvgNearAt (p1kdObU h x) := by
  have ha := p1hv6_mem x.down.2 g₁ g₂
  obtain ⟨E₀, F₀, An₀, K₀⟩ := p1kd_pt h1 hL h x.down ha.1 ha.2
  obtain ⟨A', h3, h4⟩ := K₀.exists_near (hr.hemi _ (p1hh_norm_lt x.down) _)
  exact ⟨_, p1bvThC_holo _ ha.1 _, _, A', h3, h4⟩

include h1 hL g₁ g₂ in
/-- **The two fibre maps at a point with both gluing parameters `≠ 0`.** -/
theorem p1kd_loc {χ : S2D} (hχ : P1BvgHol χ) (p : p1Conf3)
    {A' : SectionAtlas (E := E2) sphere3 ncMU} (hA' : DiscsInCharts A')
    (hn : P1bvgNear χ p A' (p1kdObU h x)) :
    P1bvgOut (ΦC) (p1kdObU h) (p1kdRpU h) χ p hA' C.δ C.h0 C.hmono x ∧
      P1bvgIn (ΦC) (p1kdObU h) (p1kdRpU h) χ p hA' C.δ C.h0 C.hmono x := by
  obtain ⟨ha₁, ha₂⟩ := p1hv6_mem x.down.2 g₁ g₂
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto A' rfl
  obtain ⟨φ, hh₀, hw₀⟩ := hn
  obtain ⟨E₀, F₀, An₀, K₀⟩ := p1kd_pt h1 hL h x.down ha₁ ha₂
  set T : ET 0 → S2 → S2 := fun u => p1g49Tx C D.lab (p1bvgConf p1Std p) u with hTdef
  have hT₀ : p1bvgT p φ = T x.down.1 := funext fun y =>
    (K₀.T_eq φ y).trans (p1kd_T hL D.lab (p1bvgConf p1Std p) ⟨ha₁, ha₂⟩ y).symm
  rw [hT₀] at hh₀ hw₀
  obtain ⟨As, -, hDu⟩ := exists_atlas_two contMDiff_ncMU.continuous χ.continuous
  obtain ⟨B, F, U, hBo, hBΛ, hF, hUo, hxU, hUB, hUp⟩ := p1g50_fwd_raw C D.lab
    (p1bvgConf p1Std p) χ.contMDiff hDu C.δ C.h0 C.hmono (x₀ := x.down.1) ⟨ha₁, ha₂⟩ hh₀
  have hdU : IsScDomain ET U := (relOpen_of_isOpen hUo).isScDomain
  have hF' := ((p1ncbIncl (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto χ.contMDiff
    (reAtlasD (χ : S2 → S2) As hDu) discsInCharts_reAtlasD C.δ C.h0 C.hmono)).isScSmooth
    (isScDomain_univ _)).comp hdU (isScDomain_univ _) (hF.of_subset hdU hUB) (mapsTo_univ _ _)
  have hlU : ∀ u ∈ U, u.1 ∈ t4kΛ ×ˢ t4kΛ := fun u hu => hBΛ (hUB hu)
  obtain ⟨O, hOB⟩ := p1bvC_exists_ops C A' C.δ C.h0 C.hmono D.lab (v₀ := x.down.1.1) ha₁ ha₂
  have hll : ∀ u, p1csEnc.symm (p1csLam C D.lab u) = (u.1, p1cevLin C D.lab u) :=
    fun u => p1csEnc_symm_lam _ _ u
  have hΘl : ∀ u, p1bvThC D.lab (p1csEnc.symm (p1csLam C D.lab u)).1.1
      (p1csEnc.symm (p1csLam C D.lab u)).1.2 = p1bvThC D.lab u.1.1 u.1.2 := fun u => by rw [hll]
  have hl0 : p1csLam C D.lab x.down.1 ≠ 0 := fun k => g₁ (by
    have k1 := congrArg (fun q => q.1.1) (hll x.down.1)
    rw [k, map_zero] at k1
    exact k1.symm)
  have hsa : ∀ᶠ l' in 𝓝 (p1csLam C D.lab x.down.1),
      (p1csEnc.symm l').1.1 ∈ t4kΛ ∧ ∀ y : S2,
      ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun q : (Fin 10 → ℝ) × S2 => p1bvThC D.lab (p1csEnc.symm q.1).1.1
          (p1csEnc.symm q.1).1.2 q.2) (l', y) := by
    have hl₀ : p1csLam C D.lab x.down.1 ∈ p1g48LamU := by
      change (p1csEnc.symm _).1.1 ∈ t4kΛ ∧ (p1csEnc.symm _).1.2 ∈ t4kΛ
      rw [hll]; exact ⟨ha₁, ha₂⟩
    filter_upwards [isOpen_p1g48LamU.mem_nhds hl₀] with l' hl'
    exact ⟨hl'.1, fun y => p1bvg_sΘ_C _ hl' y⟩
  obtain ⟨G', hG'o, hxG', A, Bm, hA, hB, H⟩ := p1bvg_side (dα := C.δ 0) (X := chain3.X)
    (Y := ntFib C) (Rp := p1bvgRpC C)
    (An := IsAntiOff jStd chain3.X ntCentre3.fold)
    (αp := fun v : ℂ × ℂ => v.1) (Θ := fun v => p1bvThC D.lab v.1 v.2)
    (dn := fun v => p1bvcDn v.2) (up := fun v => p1bvcUp v.2)
    (η := fun u => p1bvcEta u.1.2 (ntKEta C u.2)) (T := T)
    (S := univ) hχ p1Std p hA' GS hUo hxU (mem_univ _)
    ((p1cev_clm_isScSmooth (p1csLam C D.lab)).of_subset hdU (subset_univ _))
    (πa := fun l => (p1csEnc.symm l).1.1)
    (πΘ := fun l => p1bvThC D.lab (p1csEnc.symm l).1.1 (p1csEnc.symm l).1.2)
    hl0 (fun u _ _ => congrArg (fun q => q.1.1) (hll u))
    (fun u _ _ => hΘl u)
    hsa (fun u hu _ => (hlU u hu).1) (fun u hu _ => p1bvThC_holo _ (hlU u hu).1 _)
    (fun u hu _ y => p1kd_T hL D.lab (p1bvgConf p1Std p) (hlU u hu) y)
    (fun u hu _ => p1g49_continuous_Tx C _ _ (hlU u hu))
    (fun u hu _ => (hUp u hu).1) hDu hF'
    (fun u hu _ => (hUp u hu).2.2) hw₀ O (fun v F F' => p1bvcUp_add F F')
    (fun F F' x x' h h' => IsFormRep.add h h')
    (fun v hv F hF _ => p1bvcDn_anti (hOB v hv).2 hF)
  have hGU : IsOpen (G' ∩ U) := hG'o.inter hUo
  refine ⟨⟨G' ∩ U, A, hGU, ⟨hxG', hxU⟩, hA.mono hGU inter_subset_left, fun y hy v ζ hv => ?_⟩,
    ⟨G' ∩ U, Bm, hGU, ⟨hxG', hxU⟩, hB.mono hGU inter_subset_left, fun y hy w ζ hw => ?_⟩⟩
  · obtain ⟨E, Fm, An, K⟩ := p1kd_pt h1 hL h y.down (hlU _ hy.2).1 (hlU _ hy.2).2
    exact (H y.down.1 hy.1 (mem_univ _) K).1 v ζ hv
  · obtain ⟨E, Fm, An, K⟩ := p1kd_pt h1 hL h y.down (hlU _ hy.2).1 (hlU _ hy.2).2
    exact (H y.down.1 hy.1 (mem_univ _) K).2 w ζ hw

include h1 hL g₁ g₂ in
/-- **The sections along the identity near a point with both gluing parameters `≠ 0`.** -/
theorem p1kd_sec {χ : S2D} (p : p1Conf3) (A' : SectionAtlas (E := E2) sphere3 ncMU)
    (hn : P1bvgNear χ p A' (p1kdObU h x)) :
    P1ollSec (p1kdObU h) χ p A' C.δ C.h0 C.hmono x := by
  obtain ⟨ha₁, ha₂⟩ := p1hv6_mem x.down.2 g₁ g₂
  obtain ⟨φ, hh₀, -⟩ := hn
  set T : ET 0 → S2 → S2 := fun u => p1g49Tx C D.lab (p1bvgConf p1Std p) u with hTdef
  have hT : ∀ y : ULift.{1} OC, y.down.1.1 ∈ t4kΛ ×ˢ t4kΛ →
      ∀ φ : (p1kdObU h y).dom.Iso sphere3, p1bvgT p φ = T y.down.1 := fun y hy φ => by
    obtain ⟨E₀, F₀, An₀, K₀⟩ := p1kd_pt h1 hL h y.down hy.1 hy.2
    exact funext fun z =>
      (K₀.T_eq φ z).trans (p1kd_T hL D.lab (p1bvgConf p1Std p) hy z).symm
  rw [hT x ⟨ha₁, ha₂⟩ φ] at hh₀
  obtain ⟨As, -, hDu⟩ := exists_atlas_two contMDiff_ncMU.continuous χ.continuous
  obtain ⟨B, F, U, hBo, hBΛ, hF, hUo, hxU, hUB, hUp⟩ := p1g50_fwd_raw C D.lab
    (p1bvgConf p1Std p) χ.contMDiff hDu C.δ C.h0 C.hmono (x₀ := x.down.1) ⟨ha₁, ha₂⟩ hh₀
  have hdU : IsScDomain ET U := (relOpen_of_isOpen hUo).isScDomain
  exact p1oll_sec_of A' C.δ C.h0 C.hmono hDu hUo hxU (hF.of_subset hdU hUB) (T := T)
    (fun y hy φ => hT y (hBΛ (hUB hy)) φ) (fun u hu => (hUp u hu).1) fun u hu => (hUp u hu).2.2

end Chart

end GWMemoir
