import GWMemoir.P1Hw7
import GWMemoir.P1He8

/-!
# The lift to a chart at a twisted nodal centre, for a family of twisted maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Proposition 3.39.

The source is a family of maps near one node (`P1ncSrc`), in a coordinate `S_{c(s)} y` of the main
sphere, with twists given by two families `P1hwFm` whose parameter depends on the point `s`; for a
chart on the chain of three spheres near `a₁ ≠ 0 = a₂` this parameter is `a₁(s)`.

* `P1hwSrc`: the source with its twists;
* **`p1hw_liftN`**: the lift to a chart at a twisted nodal centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The source with its twists -/

section Src

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- **A family of maps near one node with twists**: the twist at the point `s` is
`c(b(s), S_{c(s)}y)` on the main and `d(b(s), y)` on the ghost sphere. -/
structure P1hwSrc {S : ScBanach} (U : Set (S 0)) (s₀ : S 0) (V : S 0 → S2 → S2)
    (θ : S 0 → S2 → E2) (a c : S 0 → ℂ) (x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0)
    (cs ds : Q → S2 → p1Conf3) (Λs : Set Q) (b : S 0 → Q) (Ts : S 0 → P1hdTw twoSpheres)
    (ρ : ℝ) : Prop where
  src : P1ncSrc hA δ h0 hmono hD U s₀ V θ a c x
  fm : P1hwFm cs ds Λs
  b_smooth : IsScSmooth (F := ScBanach.const Q) U b
  b_mem : ∀ s ∈ U, b s ∈ Λs
  flat : ∀ s ∈ U, P1hfFlat (Ts s) ρ
  main : ∀ s ∈ U, ∀ y, (Ts s).c (Sum.inl y : S22) = cs (b s) (p1nc1Sc (c s) y)
  ghost : ∀ s ∈ U, ∀ y, (Ts s).c (Sum.inr y : S22) = ds (b s) y

theorem P1hwSrc.mono {S : ScBanach} {U U' : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} {a c : S 0 → ℂ} {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0}
    {cs ds : Q → S2 → p1Conf3} {Λs : Set Q} {b : S 0 → Q} {Ts : S 0 → P1hdTw twoSpheres} {ρ : ℝ}
    (H : P1hwSrc U s₀ V θ a c x cs ds Λs b Ts ρ) (hU' : IsOpen U') (hs : s₀ ∈ U')
    (hsub : U' ⊆ U) : P1hwSrc U' s₀ V θ a c x cs ds Λs b Ts ρ where
  src := H.src.mono hU' hs hsub
  fm := H.fm
  b_smooth := H.b_smooth.of_subset (p1nsi_isScDomain hU') hsub
  b_mem s hs := H.b_mem s (hsub hs)
  flat s hs := H.flat s (hsub hs)
  main s hs := H.main s (hsub hs)
  ghost s hs := H.ghost s (hsub hs)

end Src

/-! ## 2. The parameters of the domain maps and the target maps -/

section Par

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- The parameters `(P, (c', c))` of the domain maps. -/
def p1hwPk (P : ℂ × P1tcW) (c c' : ℂ) : ℂ × P1ncW := (P.1, (P.2, (c', c)))

/-- The ghost map as a function of the parameters. -/
def p1hwCC (q : ℂ × P1ncW) : p1Conf3 := p1ttCg (fun q => p1tcK1 (p1ncJ q))
  (fun q => p1tcK2 (p1ncJ q)) (fun q => p1tcDm (p1ncJ q)) q

lemma p1hwCC_Pk (P : ℂ × P1tcW) (c c' : ℂ) :
    p1hwCC (p1hwPk P c c') = p1ttCg p1tcK1 p1tcK2 p1tcDm P := rfl

lemma p1hwCA_Pk (P : ℂ × P1tcW) (c c' : ℂ) : p1ncCA (p1hwPk P c c') = p1ncDA P c c' := rfl

lemma p1hwCC_smooth {q : ℂ × P1ncW} (h : q ∈ p1ncL) :
    ContMDiffAt 𝓘(ℝ, ℂ × P1ncW) p1I3 ∞ p1hwCC q := by
  have H := p1nc1_coef q.2
  exact (p1tt_families H.k1_smooth H.k2_smooth H.dp_smooth H.dm_smooth).2.2 q h.1

/-- **The target maps between two families near one node**, near the base point `q₀`, `κ₀` of the
parameters of the domain maps and of the twists. -/
theorem p1hw_targets {cs ds ct dt : Q → S2 → p1Conf3} {Λ : Set Q} (H : P1hwFm cs ds Λ)
    (H' : P1hwFm ct dt Λ) {q₀ : ℂ × P1ncW} (hq₀ : q₀ ∈ p1ncL) {κ₀ : Q} (hκ₀ : κ₀ ∈ Λ)
    (hf : p1Mob (p1ncCA q₀) (pt 2) = pt 2) (hg : p1Mob (p1hwCC q₀) (pt 2) = pt 2) :
    ∃ (g : S2 → S2) (Λ' : Set ((ℂ × P1ncW) × Q)), (q₀, κ₀) ∈ Λ' ∧
      P1heNear g (p1hwG (fun q y => cs q.2 y) (fun q y => ct q.2 y) fun q => p1ncCA q.1)
        (p1hwG (fun q y => ds q.2 y) (fun q y => dt q.2 y) fun q => p1hwCC q.1) Λ' := by
  have S1 := H.comp (R := (ℂ × P1ncW) × Q) (φ := Prod.snd) contDiff_snd
  have S2' := H'.comp (R := (ℂ × P1ncW) × Q) (φ := Prod.snd) contDiff_snd
  obtain ⟨c₀, hn⟩ := S1.near
  obtain ⟨c₀', hn'⟩ := S2'.near
  have hsub : ∀ q ∈ p1ncL ×ˢ Λ, q ∈ (Prod.snd : (ℂ × P1ncW) × Q → Q) ⁻¹' Λ := fun q hq => hq.2
  obtain ⟨Λ', -, h1, h2⟩ := p1hw_near (c := fun q y => cs q.2 y) (d := fun q y => ds q.2 y)
    (c' := fun q y => ct q.2 y) (d' := fun q y => dt q.2 y) (p1ncL_isOpen.prod H.isOpen)
    (fun κ hκ => S1.main_smooth κ (hsub κ hκ)) (fun κ hκ => S1.ghost_smooth κ (hsub κ hκ))
    (fun κ hκ => S2'.main_smooth κ (hsub κ hκ)) (fun κ hκ => S2'.ghost_smooth κ (hsub κ hκ))
    (hn.mono fun y h κ hκ => h κ (hsub κ hκ)) (hn'.mono fun y h κ hκ => h κ (hsub κ hκ))
    (cf := fun q => p1ncCA q.1) (cg := fun q => p1hwCC q.1)
    (fun κ hκ => p1he_smooth_fst (p1ncCA_smooth hκ.1))
    (fun κ hκ => p1he_smooth_fst (p1hwCC_smooth hκ.1)) (κ₀ := (q₀, κ₀)) ⟨hq₀, hκ₀⟩ hf hg
  exact ⟨_, Λ', h1, h2⟩

end Par

/-! ## 3. The lift to a chart at a twisted nodal centre -/

section LiftN

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw)
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

local notation "ηB" => p1NEta hB δ h0 hmono hDB

/-- **A lift with values in a chart at a twisted nodal centre.** -/
structure P1hwLiftN (T' : P1hdTw twoSpheres) (N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)) (η₀ : ℝ)
    {S : ScBanach} (U : Set (S 0)) (s₀ : S 0) (Ts : S 0 → P1hdTw twoSpheres)
    (W : S 0 → twoSpheres.S → S2) (a : S 0 → ℂ) (f : p1Conf3)
    (x₀' : (p1NEuSc hB δ h0 hmono hDB) 0) (a' : S 0 → ℂ)
    (X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0) (DB DC : S 0 → p1Conf3) : Prop where
  isOpen : IsOpen U
  mem : s₀ ∈ U
  fst_smooth : IsScSmooth (F := ScBanach.const ℂ) U a'
  snd_smooth : IsScSmooth U X
  fst_base : a' s₀ = 0
  snd_base : X s₀ = x₀'
  mem_N : ∀ s ∈ U, X s ∈ N₂
  fst_lt : ∀ s ∈ U, ‖a' s‖ < η₀ ∧ ‖a' s‖ < saA1 hGC
  proj : ∀ s ∈ U, p1NProj hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff (a' s) (X s) = X s
  rel : ∀ s ∈ U, P1hwRel (Ts s) T' (W s) (p1NPre p1NLoc (ηB (X s))) (a s) (a' s) f (DB s) (DC s)

set_option maxHeartbeats 3200000 in
-- the domain maps, the lift and the relation are combined
include hG hs1 hGC hsB hδ0 hδ hW in
/-- The lift to a chart at a twisted nodal centre, before the projection. -/
theorem p1hw_liftN_core {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} {a c : S 0 → ℂ} {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0}
    {cs ds : Q → S2 → p1Conf3} {Λs : Set Q} {b : S 0 → Q} {Ts : S 0 → P1hdTw twoSpheres} {ρ : ℝ}
    (HS : P1hwSrc U s₀ V θ a c x cs ds Λs b Ts ρ) (T' : P1hdTw twoSpheres) {e f : p1Conf3}
    (he2 : p1Mob e (pt 2) = pt 2) (hf2 : p1Mob f (pt 2) = pt 2)
    (hcc : p1Mob e (nodeU_chart.symm 1) = nodeU_chart.symm (c s₀))
    (hf : (p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1) ∨
      (p1Mob f (pt 0) = pt 1 ∧ p1Mob f (pt 1) = pt 0))
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0}
    (hbV : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inl y) =
      p1Mob (cs (b s₀) (p1Mob e y)) (V s₀ (p1Mob e y)))
    (hbu : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inr y) =
      p1Mob (ds (b s₀) (p1Mob f y)) ((φp).symm (θ s₀ (p1Mob f y))))
    (hn : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U hB δ h0 hmono hDB (fun y => T'.c (Sum.inl y)) x₀') (pt 1)))
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    (hx₀' : x₀' ∈ N₂) :
    ∃ (V₄ : Set (S 0)) (P : S 0 → ℂ × P1tcW) (X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0),
      IsOpen V₄ ∧ s₀ ∈ V₄ ∧ V₄ ⊆ U ∧ IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) V₄ P ∧
      IsScSmooth V₄ X ∧ (P s₀).1 = 0 ∧ X s₀ = x₀' ∧ ∀ s ∈ V₄, X s ∈ N₂ ∧
        P1hwRel (Ts s) T' (P1ncPair (V s) (fun y => (φp).symm (θ s y)) (c s))
          (p1NPre p1NLoc (ηB (X s))) (a s) (P s).1 f (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s))
          (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) := by
  have hUo := HS.src.far.isOpen
  have hs₀ := HS.src.far.mem
  have h12 : (pt 1 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
  have hsl := HS.fm.slice (HS.b_mem s₀ hs₀)
  -- the moved point
  set q : S2 := p1Mob e (pt 1) with hq
  have hq2 : q ≠ pt 2 := fun h => h12 (p1Mob_injective e (h.trans he2.symm))
  have hrelU : ∀ y, p1hk1U hB δ h0 hmono hDB (fun y => T'.c (Sum.inl y)) x₀' y =
      (fun y => p1Mob (cs (b s₀) y) (V s₀ y)) (p1Mob e y) := hbV
  have hbase : p1Mob (cs (b s₀) q) (V s₀ q) = p1Mob (T'.c (Sum.inl (pt 1))) (pt 1) :=
    (hrelU (pt 1)).symm.trans (p1hk1U_sigma hB δ h0 hmono hDB (fun y => T'.c (Sum.inl y)) x₀')
  have hinjq := p1hk3_inj_comp (e := e) (P := pt 1) (Q := q)
    (U := fun y => p1Mob (cs (b s₀) y) (V s₀ y)) rfl hrelU
    (p1hk2_mdiff hB δ h0 hmono hDB hGC hsB (p1hf_smooth_inl T') x₀' h12) hn
  obtain ⟨U₁, w₁, hU₁o, hs₁, hU₁, hw₁, hb₁, hv₁⟩ := p1hw_moved_src hA δ h0 hmono hD hG hs1
    HS.fm.isOpen HS.fm.main_smooth HS.src.far HS.b_smooth (HS.b_mem s₀ hs₀) hsl hq2 hbase hinjq
  have hU₁d := p1nsi_isScDomain hU₁o
  have HS₁ := HS.mono hU₁o hs₁ hU₁
  have hsr := HS₁.src
  -- the domain maps
  have hw0 : IsScSmooth (F := ScBanach.const ℂ) U₁ fun s => (c s)⁻¹ :=
    IsScSmooth.comp (E := S) (F := ScBanach.const ℂ) (G := ScBanach.const ℂ) hU₁d
      (p1nsi_isScDomain isOpen_ne) (IsScSmooth.of_contDiffOn_finiteDimensional
        (p1nsi_isScDomain (isOpen_ne (x := (0 : ℂ)))) (contDiffOn_id.inv fun v hv => hv))
      hsr.c_smooth fun s hs => hsr.c_ne s hs
  have hU0 : ∀ s ∈ U₁, p1ttU (c s)⁻¹ = nodeU_chart.symm (c s) := fun s hs => by
    rw [p1ttU_of (inv_ne_zero (hsr.c_ne s hs)), one_div, inv_inv]
  have hws : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U₁ fun s => ((c s)⁻¹, w₁ s) := by
    have e1 := p1cc_sm_comp (f := fun v : ℂ => (v, (0 : ℂ))) (by fun_prop) hU₁o hw0
    have e2 := p1cc_sm_comp (f := fun v : ℂ => ((0 : ℂ), v)) (by fun_prop) hU₁o hw₁
    refine IsScSmooth.congr hU₁d (fun s _ => ?_) (e1.add hU₁d e2)
    change ((c s)⁻¹ + 0, 0 + w₁ s) = _
    rw [add_zero, zero_add]
  have he0 : p1Mob e (pt 0) = p1ttU (c s₀)⁻¹ := by
    rw [hU0 s₀ hs₁, ← hcc, nodeSa_chi_symm_one]
  obtain ⟨V₂, P, c', hV₂, Hd⟩ := p1nc1_dom hU₁o hs₁ hsr.a_smooth hsr.c_smooth hws hsr.c_ne
    hsr.a_zero (fun h => by
      have h' : p1Mob e (pt 0) = p1Mob e (pt 1) := by rw [he0, ← hq, ← hb₁]; exact congrArg p1ttU h
      exact absurd (pt_injective (p1Mob_injective e h')) (by decide)) (e := e) (f := f)
    one_ne_zero he2 he0 hb₁.symm hcc hf2 hf
  have hc' : ∀ s ∈ V₂, c' s = 1 := fun s hs => by
    have h1 := Hd.scale hs (pt 0)
    rw [Hd.B0 s hs, p1nc1Sc_pt0 (Hd.c_ne s hs), ← hU0 s (hV₂ hs), ← Hd.A0 s hs] at h1
    have h2 := p1Mob_injective _ h1
    rw [p1nc1Sc_pt0 (Hd.c'_ne s hs), ← nodeSa_chi_symm_one] at h2
    have h3 := congrArg nodeU_chart h2
    rwa [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at h3
  have Hd₁ := Hd.congr' (c₁ := fun _ => 1) (p1cc_sm_comp (f := fun _ : ℂ => (1 : ℂ))
    contDiff_const Hd.isOpen Hd.c_smooth) hc'
  have HP := Hd₁.par
  -- the target maps
  have hDA₀ : ∀ y, p1Mob (p1ncCA (p1hwPk (P s₀) (c s₀) 1)) y = p1Mob e y := Hd₁.DA_base
  have hDC₀ : ∀ y, p1Mob (p1hwCC (p1hwPk (P s₀) (c s₀) 1)) y = p1Mob f y := Hd₁.DC_base
  have hA1 : ∀ s ∈ V₂, p1Mob (p1ncDA (P s) (c s) 1) (pt 1) = p1ttU (w₁ s) := Hd₁.A1
  obtain ⟨g, Λ', hκ', HG⟩ := p1hw_targets HS.fm
    ((P1hwFm.const (Q := Q) T').mono HS.fm.isOpen (subset_univ _))
    (q₀ := p1hwPk (P s₀) (c s₀) 1) (HP.P_mem s₀ HP.mem) (HS.b_mem s₀ hs₀)
    ((hDA₀ _).trans he2) ((hDC₀ _).trans hf2)
  set κf : S 0 → (ℂ × P1ncW) × Q := fun s => (p1hwPk (P s) (c s) 1, b s) with hκf
  have hκfs : IsScSmooth (F := ScBanach.const ((ℂ × P1ncW) × Q)) V₂ κf :=
    HP.P_smooth.scPair (p1nsi_isScDomain Hd.isOpen)
      (HS₁.b_smooth.of_subset (p1nsi_isScDomain Hd.isOpen) hV₂)
  have hκc : ContinuousOn κf V₂ := (hκfs 0).continuousOn_base
  have hV₂'o := hκc.isOpen_inter_preimage Hd.isOpen HG.isOpen
  have Hd₂ := Hd₁.mono hV₂'o ⟨Hd.mem, hκ'⟩ inter_subset_left
  have hV₂'d := p1nsi_isScDomain hV₂'o
  have HS₂ := HS₁.mono hV₂'o ⟨Hd.mem, hκ'⟩ (inter_subset_left.trans hV₂)
  have hGA : ∀ s y v v', v' = p1hwG (fun q y => cs q.2 y) (fun _ y => T'.c (Sum.inl y : S22))
      (fun q => p1ncCA q.1) (κf s) y v ↔ p1Mob (T'.c (Sum.inl y : S22)) v' =
        p1Mob (cs (b s) (p1Mob (p1ncDA (P s) (c s) 1) y)) v := fun s y v v' => p1hwG_iff
  have hGC' : ∀ s y v v', v' = p1hwG (fun q y => ds q.2 y) (fun _ y => T'.c (Sum.inr y : S22))
      (fun q => p1hwCC q.1) (κf s) y v ↔ p1Mob (T'.c (Sum.inr y : S22)) v' =
        p1Mob (ds (b s) (p1tcC (P s) y)) v := fun s y v v' => p1hwG_iff
  -- the lift
  obtain ⟨V₃, hV₃o, hs₃, hV₃, X, hX, hX0, -, HX⟩ := p1he_toN hA hG hs1 HG hD hB
    hDB hGC hsB hδ0 hδ hW HS₂.src Hd₂.par (l := κf) (hκfs.of_subset hV₂'d inter_subset_left)
    (fun s hs => hs.2)
    (fun s hs => ((hGA s _ _ _).2 (by
      have h := (hv₁ s (hV₂ hs.1)).symm
      rw [← hA1 s hs.1] at h
      exact h)).symm) hN₂o hadm₂ hx₀'
    (fun y => (hGA s₀ _ _ _).2 ((hbV y).trans (by rw [← hDA₀ y]; rfl)))
    (fun y => (hGC' s₀ _ _ _).2 ((hbu y).trans (by rw [← hDC₀ y]; rfl)))
  have hV₃d := p1nsi_isScDomain hV₃o
  have Hd₃ := Hd₂.mono hV₃o hs₃ hV₃
  have HS₃ := HS₂.mono hV₃o hs₃ hV₃
  -- the relation of the twisted maps
  obtain ⟨ρ', hT'⟩ := p1hf_exists_flat T'
  obtain ⟨V₄, hV₄o, hs₄, hV₄, HR⟩ := p1hw_ncRel Hd₃
    ((HS₃.src.a_smooth 0).continuousOn_base) (HS.flat s₀ hs₀).pos hT'.pos
  have hV₄d := p1nsi_isScDomain hV₄o
  refine ⟨V₄, P, X, hV₄o, hs₄,
    hV₄.trans (hV₃.trans (inter_subset_left.trans (hV₂.trans hU₁))),
    Hd₃.P_smooth.of_subset hV₄d hV₄, hX.of_subset hV₄d hV₄, Hd₁.P_zero, hX0, fun s hs => ?_⟩
  have hs3 := hV₄ hs
  obtain ⟨k1, k2, k3⟩ := HX s hs3
  refine ⟨k1, ?_⟩
  have h := HR s hs (Pa := (ℂ × P1ncW) × Q) (κ := κf s) (cs := fun q y => cs q.2 y)
    (ds := fun q y => ds q.2 y) (ct := fun _ y => T'.c (Sum.inl y : S22))
    (dt := fun _ y => T'.c (Sum.inr y : S22)) (DA := fun q => p1ncCA q.1)
    (DC := fun q => p1hwCC q.1) (HS₃.flat s hs3) hT' (HS₃.main s hs3) (HS₃.ghost s hs3)
    (fun y => by rw [p1nc1Sc_one]) (fun y => rfl) rfl rfl k2 k3
  rwa [p1ncPair_one] at h

set_option maxHeartbeats 1600000 in
-- the lift is combined with the projection
include hG hs1 hGC hsB hδ0 hδ hW in
/-- **The lift to a chart at a twisted nodal centre.** -/
theorem p1hw_liftN {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} {a c : S 0 → ℂ} {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0}
    {cs ds : Q → S2 → p1Conf3} {Λs : Set Q} {b : S 0 → Q} {Ts : S 0 → P1hdTw twoSpheres} {ρ : ℝ}
    (HS : P1hwSrc U s₀ V θ a c x cs ds Λs b Ts ρ) (T' : P1hdTw twoSpheres) {e f : p1Conf3}
    (he2 : p1Mob e (pt 2) = pt 2) (hf2 : p1Mob f (pt 2) = pt 2)
    (hcc : p1Mob e (nodeU_chart.symm 1) = nodeU_chart.symm (c s₀))
    (hf : (p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1) ∨
      (p1Mob f (pt 0) = pt 1 ∧ p1Mob f (pt 1) = pt 0))
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0}
    (hbV : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inl y) =
      p1Mob (cs (b s₀) (p1Mob e y)) (V s₀ (p1Mob e y)))
    (hbu : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inr y) =
      p1Mob (ds (b s₀) (p1Mob f y)) ((φp).symm (θ s₀ (p1Mob f y))))
    (hn : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U hB δ h0 hmono hDB (fun y => T'.c (Sum.inl y)) x₀') (pt 1)))
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    (hx₀' : x₀' ∈ N₂) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (V₁ : Set (S 0)) (a' : S 0 → ℂ) (X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0)
      (DB DC : S 0 → p1Conf3), V₁ ⊆ U ∧
      P1hwLiftN hB hDB hGC hσD T' N₂ η₀ V₁ s₀ Ts
        (fun s => P1ncPair (V s) (fun y => (φp).symm (θ s y)) (c s)) a f x₀' a' X DB DC := by
  obtain ⟨V₄, P, X, hV₄o, hs₄, hV₄, hPs, hX, hP0, hX0, HX⟩ := p1hw_liftN_core hA hG hs1 hD hB hDB
    hGC hsB hδ0 hδ hW HS T' he2 hf2 hcc hf hbV hbu hn hN₂o hadm₂ hx₀'
  have hV₄d := p1nsi_isScDomain hV₄o
  -- the projection
  have hP1 : IsScSmooth (F := ScBanach.const ℂ) V₄ fun s => (P s).1 :=
    p1cc_sm_comp (f := fun v : ℂ × P1tcW => v.1) contDiff_fst hV₄o
      hPs
  have hPc : ContinuousOn (fun s => ‖(P s).1‖) V₄ := hP1.isSc1.isSc0.continuousOn_base.norm
  set V₅ : Set (S 0) := V₄ ∩ (fun s => ‖(P s).1‖) ⁻¹' Iio (min η₀ (saA1 hGC)) with hV₅
  have hV₅o : IsOpen V₅ := hPc.isOpen_inter_preimage hV₄o isOpen_Iio
  have hs₅ : s₀ ∈ V₅ := ⟨hs₄, by
    change ‖(P s₀).1‖ < _; rw [hP0, norm_zero]; exact lt_min hη₀ (saA1_pos hGC)⟩
  have hV₅d := p1nsi_isScDomain hV₅o
  have hlt : ∀ s ∈ V₅, ‖(P s).1‖ < saA1 hGC := fun s hs =>
    lt_of_lt_of_le hs.2 (min_le_right _ _)
  set X' : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0 := fun s =>
    p1NProj hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff (P s).1 (X s) with hX'
  have hX's : IsScSmooth V₅ X' := p1ng1_proj_comp hB hDB hGC hσD hδ0 isCutoff_stdCutoff hV₅d
    (hP1.of_subset hV₅d inter_subset_left)
    (hX.of_subset hV₅d inter_subset_left) hlt
  have hX'z : ∀ s, (P s).1 = 0 → X' s = X s := fun s h => by
    rw [hX']; simp only [h]; exact p1NProj_zero hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff _
  have hX'0 : X' s₀ = x₀' := (hX'z s₀ hP0).trans hX0
  have hX'c : ContinuousOn X' V₅ := hX's.isSc1.isSc0.continuousOn_base
  set V₆ : Set (S 0) := V₅ ∩ X' ⁻¹' N₂ with hV₆
  have hV₆o : IsOpen V₆ := hX'c.isOpen_inter_preimage hV₅o hN₂o
  have hs₆ : s₀ ∈ V₆ := ⟨hs₅, (congrArg (· ∈ N₂) hX'0).mpr hx₀'⟩
  have hV₆d := p1nsi_isScDomain hV₆o
  have h64 : V₆ ⊆ V₄ := fun s hs => hs.1.1
  refine ⟨V₆, fun s => (P s).1, X', fun s => p1ttCf p1tcK1 p1tcK2 p1tcDp (P s),
    fun s => p1ttCg p1tcK1 p1tcK2 p1tcDm (P s),
    h64.trans hV₄, ?_⟩
  exact
    { isOpen := hV₆o
      mem := hs₆
      fst_smooth := hP1.of_subset hV₆d h64
      snd_smooth := hX's.of_subset hV₆d inter_subset_left
      fst_base := hP0
      snd_base := hX'0
      mem_N := fun s hs => hs.2
      fst_lt := fun s hs => ⟨lt_of_lt_of_le hs.1.2 (min_le_left _ _), hlt s hs.1⟩
      proj := fun s hs => congrArg (fun L => L (X s))
        (p1NProj_idem hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff (hlt s hs.1))
      rel := fun s hs => by
        refine (HX s (h64 hs)).2.congr (fun h => by rw [hX'z s h]) fun ha' y => ?_
        have m1 := (HX s (h64 hs)).1
        obtain ⟨ζ, hζ⟩ := hadm₂ _ m1
        obtain ⟨ζ', hζ'⟩ := hadm₂ _ hs.2
        exact p1inw_gl_proj hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff hsB ha' (hlt s hs.1)
          (X s) hζ hζ' y }

end LiftN

end GWMemoir
