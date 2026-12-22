import GWMemoir.P1MXa4
import GWMemoir.P1MXa5

/-!
# The neck part of a transition for general neck coefficients

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58), §3.1 and
Lemmas 3.14–3.17 (transitions between the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

The statement of `GWMemoir.p1mx_neck` for arbitrary neck coefficients `κ₁, κ₂, d₊, d₋` on
`ℂ × W` (`P1mxCoef`, the coefficient part of `GWMemoir.P1ttCoef`) and any sc-smooth parameter map
`P : S → ℂ × W` with `b(P s) = a(s)`.  This is the form in which one neck of a corner chart is
treated while the other neck is glued: the other gluing parameter is one of the coordinates of
`W` or of `S`.  The domain maps are `D_κ = p1ttCf κ₁ κ₂ d₊` on the main sphere and
`C_κ = p1ttCg κ₁ κ₂ d₋` on the ghost sphere.

* `P1mxSidesC`: the relations of the two sides over `a = 0`, with a map `C` of the ghost sphere;
* `P1mxNeckForm`: the domain map is the inverse neck map of the data on the neck;
* **`p1mx_neck_tt`**: the neck part near `a = 0`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- The relations of the two sides on the necks `s > σ`, `a = 0`, with a map `C` of the ghost
sphere. -/
def P1mxSidesC (g D C : S2 → S2) (η η' : Section E2 twoSpheres) (σ : ℝ) : Prop :=
  ∀ s, σ < s → ∀ t,
    p1NPre p1NLoc η' (Sum.inl (p1ng1Pt s t)) = g (p1NPre p1NLoc η (Sum.inl (D (p1ng1Pt s t)))) ∧
    p1NPre p1NLoc η' (Sum.inr (p1ng1Pt s t)) = g (p1NPre p1NLoc η (Sum.inr (C (p1ng1Pt s t))))

/-- **Neck coefficients near `(0, w₀)`**: for every large height `h₁` they satisfy the hypotheses of
Theorem 2.57 for small `ε`. -/
structure P1mxCoef {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (w₀ : W)
    (bf k1 k2 dp dm : ℂ × W → ℂ) (M : ℝ) (Vw : Set W) : Prop where
  k1_smooth : ContDiff ℝ ∞ k1
  k2_smooth : ContDiff ℝ ∞ k2
  dp_smooth : ContDiff ℝ ∞ dp
  dm_smooth : ContDiff ℝ ∞ dm
  M_nonneg : 0 ≤ M
  cpt : ∃ Kv : Set W, IsCompact Kv ∧ Vw ⊆ Kv
  mem : w₀ ∈ Vw
  hyp : ∀ h₁, 3 * M + 1 ≤ h₁ → ∃ ε > 0, p1ttHyp ε Vw h₁ bf k1 k2 dp dm M

theorem P1ttCoef.toMx {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {w₀ : W}
    {bf k1 k2 dp dm PA : ℂ × W → ℂ} {M : ℝ} {Vw : Set W} {N : Set (ℂ × W)}
    (H : P1ttCoef w₀ bf k1 k2 dp dm PA M Vw N) : P1mxCoef w₀ bf k1 k2 dp dm M Vw :=
  ⟨H.k1_smooth, H.k2_smooth, H.dp_smooth, H.dm_smooth, H.M_nonneg, H.cpt, H.mem, H.hyp⟩

/-- **The inverse neck map on `V`**: for one height `h₁` the parameter `P(s)` lies in the domain of
the data of Theorem 2.57 for all `s ∈ V`; the domain map on the neck is then given by
`GWMemoir.p1tt_dom_neck`. -/
def P1mxNeckForm {X W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (bf k1 k2 dp dm : ℂ × W → ℂ) (M : ℝ) (Vw : Set W) (P : X → ℂ × W) (V : Set X) : Prop :=
  ∃ ε h₁ : ℝ, ∃ _ : p1ttHyp ε Vw h₁ bf k1 k2 dp dm M, ∀ s ∈ V, P s ∈ tr257_dom ε Vw

section Neck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

set_option maxHeartbeats 2000000 in
-- the assembly uses the full data of the equations of Theorem 2.57 for two atlases
include hGC hσD hδ0 hδ hW hs1 hsB hβ in
/-- **The neck part of a transition near `a = 0`**, for general neck coefficients. -/
theorem p1mx_neck_tt {g : S2 → S2} (hgc : Continuous g)
    {O : Set E2} {Ge : E2 → E2} (hOo : IsOpen O) (hGes : ContDiff ℝ ∞ Ge)
    (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source)
    (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
    {w₀ : W} {bf k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} {Vw : Set W}
    (HC : P1mxCoef w₀ bf k1 k2 dp dm M Vw)
    {S : ScBanach} {Us : Set (S 0)} (hUs : IsOpen Us)
    {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) Us a)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hxs : IsScSmooth Us x)
    {P : S 0 → ℂ × W} (hPs : IsScSmooth (F := ScBanach.const (ℂ × W)) Us P)
    (hPb : ∀ s ∈ Us, bf (P s) = a s) (hPz : ∀ s ∈ Us, a s = 0 ↔ (P s).1 = 0)
    {s₀ : S 0} (hs₀ : s₀ ∈ Us) (hP₀ : P s₀ = ((0 : ℂ), w₀))
    (hadm₁ : ∀ s ∈ Us, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} (hr₀' : x₀' ∈ N₂)
    (hOg : ∀ y, φp (p1NPre p1NLoc (ηA (x s₀)) (Sum.inr y)) ∈ O)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (σ₁ : ℝ) :
    ∃ σ, σ₁ ≤ σ ∧ ∀ {U₁ : Set (S 0)}, IsOpen U₁ → s₀ ∈ U₁ →
      ∀ {T : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0}, IsScSmooth U₁ T →
      (∀ s ∈ U₁, P1mxBand g (p1Mob (p1ttCf k1 k2 dp (P s))) (p1Mob (p1ttCg k1 k2 dm (P s)))
        (ηA (x s)) (ηB (T s)) σ) →
      P1mxLow (ηB x₀') (ηB (T s₀)) (σ + 1) →
      P1mxSidesC g (p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀))) (p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)))
        (ηA (x s₀)) (ηB x₀') σ →
      ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ Us ∩ U₁ ∧
        ∃ X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0, IsScSmooth V X ∧ X s₀ = x₀' ∧
        P1mxNeckForm bf k1 k2 dp dm M Vw P V ∧
        ∀ s ∈ V, X s ∈ N₂ ∧ ‖(P s).1‖ < η₀ ∧ P s ∈ p1ttLa k1 k2 ∧
          sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (dm (P s) - dp (P s))) * sdnl_cZ (P s).1 ∧
          P1mxLow (ηB (T s)) (ηB (X s)) (σ + 1) ∧
          (a s = 0 → P1mxSidesC g (p1Mob (p1ttCf k1 k2 dp (P s))) (p1Mob (p1ttCg k1 k2 dm (P s)))
            (ηA (x s)) (ηB (X s)) σ) ∧
          (a s ≠ 0 → ∀ s' ∈ Ioo σ (glLength (P s).1 - σ), ∀ t,
            p1NGl β (P s).1 (p1NPre p1NLoc (ηB (X s))) (p1ng1Pt s' t) =
              g (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s)))
                (p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Pt s' t)))) := by
  have hGm : ContDiff ℝ ∞ (p1nexG Ge) := contDiff_p1nexG hGes
  have hs0X := hs1 (glNodeX A)
  have hs0Y := hs1 (glNodeY A)
  have hs0X' := hsB (glNodeX B)
  have hs0Y' := hsB (glNodeY B)
  have hUsd : IsScDomain S Us := p1nsi_isScDomain hUs
  have ha₀ : a s₀ = 0 := (hPz s₀ hs₀).2 (by rw [hP₀])
  obtain ⟨b, hb, hBg, hb₀⟩ := p1ng1_exists_bg hA δ h0 hmono hs0X hs0Y hδ
  have hb₀' : ∀ j : Fin 2, (p1nexQk δ h0 hmono j 0 b).1 = 0 ∧
      (p1nexQk δ h0 hmono j 0 b).2.2 = 0 ∧ ∃ wb : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0),
        qP δ h0 hmono 0 wb = (p1nexQk δ h0 hmono j 0 b).2.1 ∧
          ∀ᵐ y ∂cyl, 1 < y.1 → (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) wb : ℝ × ℝ → ℝ) y =
            p1nf2Bg (p1nexCast j) y := fun j => (hb₀ j).2
  obtain ⟨Kv, hKv, hVK⟩ := HC.cpt
  obtain ⟨h₀, hh₀, hall⟩ := p1tt_theorem_2_57_sol δ h0 hmono hβ hβ hδ0 hKv hVK HC.M_nonneg
    HC.k1_smooth HC.k2_smooth HC.hyp
  obtain ⟨ε, hε, Hy, OP, hOP, hOPd, hOP0, hΦ, hsol⟩ := hall h₀ le_rfl
  set h₁ := h₀ with hh₁
  have hk0 : k1 ((0 : ℂ), w₀) = 0 := Hy.k1_zero _ HC.mem
  obtain ⟨Sn, hSn1, hSn⟩ := p1ng1_exists_nbhd hA δ h0 hmono hD (fun j => (hs1 j).ge) hOo (x s₀)
    hOg
  obtain ⟨N₃, hN₃, hN₃o, h0N₃⟩ := eventually_nhds_iff.1 hSn
  set σ : ℝ := max σ₁ (max (h₁ + Sn) (saSig hGC)) with hσdef
  have hσ1 : σ₁ ≤ σ := le_max_left _ _
  have hσh : h₁ + Sn ≤ σ := (le_max_left _ _).trans (le_max_right _ _)
  have hσs : saSig hGC ≤ σ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨σ, hσ1, fun {U₁} hU₁ hs₀₁ {T} hTs hTb hTx hx' => ?_⟩
  set Hs : ℝ := p1nsHt (p1ng1Pt (σ + 1) 0) with hHs
  have hHs1 : Hs < 1 := p1ng1_ht_pt_lt_one _
  obtain ⟨hΛo, hcf, hcg⟩ := p1tt_families HC.k1_smooth HC.k2_smooth HC.dp_smooth HC.dm_smooth
  have hκ : ((0 : ℂ), w₀) ∈ p1ttLa k1 k2 := p1ttLa_zero rfl
  -- the heights of the domain maps on the bands
  obtain ⟨H₁, hH₁1, hH₁⟩ := p1ng1_exists_height (f := p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀)))
    (p1nf4Mu (p1ttCf k1 k2 dp) ((0 : ℂ), w₀)).continuous
    (fun y hy => p1tt_cf_zero_pt2 rfl hy) hHs1
  obtain ⟨H₂, hH₂1, hH₂⟩ := p1ng1_exists_height (f := p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)))
    (p1nf4Mu (p1ttCg k1 k2 dm) ((0 : ℂ), w₀)).continuous
    (fun y hy => p1tt_cg_zero_pt2 rfl hk0 hy) hHs1
  set Hh : ℝ := max H₁ H₂ with hHh
  have hHh1 : Hh < 1 := max_lt hH₁1 hH₂1
  obtain ⟨b₂, hb₂⟩ := p1ng1_exists_ht_gt hHh1
  have hnear := (p1ng1_ht_near hcf hκ (H' := Hs) (H := Hh)
    (fun y hy => (hH₁ y hy).trans_le (le_max_left _ _))).and
    (p1ng1_ht_near hcg hκ (H' := Hs) (H := Hh)
      (fun y hy => (hH₂ y hy).trans_le (le_max_right _ _)))
  obtain ⟨K, hK, hKo, hK0⟩ := eventually_nhds_iff.1 hnear
  -- the neighbourhood of the parameters
  set η₁ : ℝ := min η₀ (glSmall (2 * σ + 5)) with hη₁
  have hη₁0 : 0 < η₁ := lt_min hη₀ (glSmall_pos _)
  set L₀ : Set (ℂ × W) := OP ∩ (p1ttLa k1 k2 ∩ (K ∩ {κ | ‖κ.1‖ < η₁})) with hL₀
  have hL₀o : IsOpen L₀ :=
    hOP.inter (hΛo.inter (hKo.inter (isOpen_lt (by fun_prop) continuous_const)))
  have hL₀0 : ((0 : ℂ), w₀) ∈ L₀ := by
    refine ⟨hOP0 _ HC.mem, hκ, hK0, ?_⟩
    change ‖(0 : ℂ)‖ < η₁; rw [norm_zero]; exact hη₁0
  -- the family of the pairs `(a, x)`
  set q : S 0 → ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 := fun s => (a s, x s)
    with hq
  have hqs : IsScSmooth Us q := has.scPair hUsd hxs
  have hqc : ContinuousOn q Us := hqs.isSc1.isSc0.continuousOn_base
  have hPc : ContinuousOn P Us := hPs.isSc1.isSc0.continuousOn_base
  set n : Fin p1mcN → S 0 → (scPair δ h0 hmono) 0 := fun k s =>
    h257_Φ δ h0 hmono hβ hβ (p1ttData Hy) (P s, p1nexQk δ h0 hmono (p1nexCast.symm k) 0
      (p1nexXiB (A := A) hGm hβ δ h0 hmono hW b (p1nexIota hA δ h0 hmono hD 0 (q s)))) with hn
  have hh₁0 : 0 ≤ h₁ := Hy.h_pos.le
  set X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0 := fun s =>
    p1ng1Pre hB δ h0 hmono hDB hGC hσD hσs hh₁0 (p1ng1Bg δ h0 hmono b) (T s) (fun k => n k s)
    with hX
  -- the first neighbourhood
  set V₂ : Set (S 0) := ((Us ∩ q ⁻¹' {p | p.2 ∈ N₃ ∧ ‖p.1‖ < glSmall (2 * b₂ + 2)}) ∩
    (Us ∩ P ⁻¹' L₀)) ∩ U₁ with hV₂
  have hV₂o : IsOpen V₂ := by
    refine ((hqc.isOpen_inter_preimage hUs ?_).inter (hPc.isOpen_inter_preimage hUs hL₀o)).inter
      hU₁
    exact (hN₃o.preimage continuous_snd).inter
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
  have hs₀2 : s₀ ∈ V₂ := by
    refine ⟨⟨⟨hs₀, h0N₃, ?_⟩, hs₀, ?_⟩, hs₀₁⟩
    · change ‖a s₀‖ < _
      rw [ha₀, norm_zero]; exact glSmall_pos _
    · change P s₀ ∈ L₀; rw [hP₀]; exact hL₀0
  have hV₂d : IsScDomain S V₂ := p1nsi_isScDomain hV₂o
  have hV₂s : V₂ ⊆ Us := fun s hs => hs.1.1.1
  have hq12 : ∀ s ∈ V₂, ‖a s‖ < 1 / 2 := fun s hs =>
    (hs.1.1.2.2 : ‖a s‖ < _).trans_le (min_le_left _ _)
  have hns : ∀ k, IsScSmooth V₂ (n k) := fun k => by
    have hDom := isScDomain_famDom (X := blocks A δ h0 hmono) p1ndt_isOpen_ball
    have hι : IsScSmooth V₂ (fun s => p1nexIota hA δ h0 hmono hD 0 (q s)) :=
      ((p1nexIota hA δ h0 hmono hD).isScSmooth (isScDomain_univ _)).comp hV₂d (isScDomain_univ _)
        (hqs.of_subset hV₂d hV₂s) (mapsTo_univ _ _)
    have hXiU := (p1nex_isScSmooth_XiB (A := A) hGm hβ δ h0 hmono hW b hb).comp hV₂d hDom hι
      fun s hs => hq12 s hs
    exact p1nex_isScSmooth_famCompSc hV₂d hOP hΦ (hPs.of_subset hV₂d hV₂s)
      (fun s hs => hs.1.2.2.1)
      (((p1nexQk δ h0 hmono _).isScSmooth (isScDomain_univ _)).comp hV₂d (isScDomain_univ _) hXiU
        fun _ _ => mem_univ _)
  have hXsm : IsScSmooth V₂ X :=
    p1ng1_pre_smooth hB δ h0 hmono hDB hGC hσD hσs hh₁0 (fun k => (hb₀ _).1) hV₂d
      (hTs.of_subset hV₂d fun s hs => hs.2) hns
  have hXc : ContinuousOn X V₂ := hXsm.isSc1.isSc0.continuousOn_base
  -- the facts on `V₂`
  have hfac : ∀ s ∈ V₂, P s ∈ tr257_dom ε Vw ∧ P s ∈ p1ttLa k1 k2 ∧ P s ∈ K ∧ ‖(P s).1‖ < η₁ ∧
      bf (P s) = a s ∧ (a s = 0 ↔ (P s).1 = 0) := fun s hs =>
    ⟨hOPd hs.1.2.2.1, hs.1.2.2.2.1, hs.1.2.2.2.2.1, hs.1.2.2.2.2.2, hPb s (hV₂s hs),
      hPz s (hV₂s hs)⟩
  have hSol' : ∀ s ∈ V₂, ∀ k : Fin 2, tr257_Solves δ h0 hmono hβ hβ
      (h257_α h₁ (P s).1) (bf (P s))
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp (P s) (z + h₁))
      (tr257_cylMap fun z => p1ncLfNm k1 k2 dm (P s) (z - h₁))
      (p1nexQk δ h0 hmono k 0 (p1ndtXi hGm hβ δ h0 hmono hW
        (bf (P s), p1nexNB δ h0 hmono 0 (x s).1 + b)))
      (n (p1nexCast k) s) := by
    intro s hs k
    have := hsol (P s, p1nexQk δ h0 hmono k 0
      (p1nexXiB (A := A) hGm hβ δ h0 hmono hW b (p1nexIota hA δ h0 hmono hD 0 (q s)))) hs.1.2.2.1
    rw [(hfac s hs).2.2.2.2.1] at this ⊢
    rw [hn]
    simp only [Equiv.symm_apply_apply]
    exact this
  -- the inverse neck map
  have hDne : ∀ s ∈ V₂, a s ≠ 0 → ∀ s' ∈ Ioo (h₁ + Sn) (glLength (P s).1 - (h₁ + Sn)),
      ∀ t, ∃ s'' t'', Sn ≤ s'' ∧ s'' ≤ glLength (a s) - Sn ∧
        p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Pt s' t) = p1ng1Pt s'' t'' := by
    intro s hs has0 s' hs' t
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hfac s hs
    have ha' : (P s).1 ≠ 0 := fun e => has0 (f6.2 e)
    obtain ⟨b', k1', k2', dp', dm', H', e0, e1, e2, e3, -⟩ := Hy.conv f1
    have eN := p1tt_Np_congr e1 e2 e3
    obtain ⟨hlen, -⟩ := p1nf2_len H' f1 ha'
    have hs2 : s' - h₁ ∈ Ioo Sn (glLength (h257_α h₁ (P s).1) - Sn) := by
      rw [hlen] at hs'; exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    obtain ⟨r1, r2⟩ := p1ng1_re_bounds H' f1 ha' hSn1 (y := (s' - h₁, t)) hs2
    rw [e0, f5] at r2
    rw [eN] at r1 r2
    have := p1tt_dom_neck Hy f1 (s := s' - h₁) (by linarith [hs2.1])
      (Or.inr (by linarith [hs2.2])) t
    rw [sub_add_cancel] at this
    exact ⟨_, _, r1, r2, this⟩
  have hDz : ∀ s ∈ V₂, a s = 0 → ∀ s', h₁ + Sn < s' →
      ∀ t, ∃ s'' t'', Sn ≤ s'' ∧
        p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Pt s' t) = p1ng1Pt s'' t'' := by
    intro s hs has0 s' hs' t
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hfac s hs
    have r1 := p1tt_re_zero Hy f1 (f6.1 has0) (y := (s' - h₁, t)) (by simp only; linarith)
    have := p1tt_dom_neck Hy f1 (s := s' - h₁) (by linarith) (Or.inl (f6.1 has0)) t
    rw [sub_add_cancel] at this
    exact ⟨_, _, (by linarith : Sn ≤ s' - h₁).trans r1, this⟩
  -- the case `a = 0`
  have hzero : ∀ s ∈ V₂, a s = 0 → P1mxLow (ηB (T s)) (ηB (X s)) (σ + 1) ∧
      P1mxSidesC g (p1Mob (p1ttCf k1 k2 dp (P s))) (p1Mob (p1ttCg k1 k2 dm (P s)))
        (ηA (x s)) (ηB (X s)) σ := by
    intro s hs has0
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hfac s hs
    obtain ⟨ζ, hN, hζ⟩ := hadm₁ s (hV₂s hs)
    obtain ⟨o1, o2, -⟩ := hN₃ _ hs.1.1.2.1
    have hbd := hTb s hs.2
    have hk : k1 (P s) = 0 := by
      have e : P s = ((0 : ℂ), (P s).2) := Prod.ext (f6.1 has0) rfl
      rw [e]; exact Hy.k1_zero _ f1.2
    have key := p1mx_pre_zero_tt hGm hβ hW hA hD hB hDB hGC hσD (p := P s) (x := x s)
      (T := T s) (n := fun k => n k s) (g := g) Hy f1 (f6.1 has0) hs0X hs0Y hs0X' hs0Y' hBg hb₀'
      (hSol' s hs) hgc hO hOs hSn1 o2 (fun s _ t => o1 _) hσs hσh hN hζ
      (D := p1Mob (p1ttCf k1 k2 dp (P s))) (C := p1Mob (p1ttCg k1 k2 dm (P s)))
      (p1nf4Mu (p1ttCf k1 k2 dp) (P s)).continuous (p1nf4Mu (p1ttCg k1 k2 dm) (P s)).continuous
      (fun s' t => p1tt_cg_zero_pt (f6.1 has0) hk s' t)
      (fun s' hs' t => p1tt_dom_neck Hy f1 (s := s') (by linarith) (Or.inl (f6.1 has0)) t)
      (fun s' hs' t => (hbd s' hs' t).1) (fun s' hs' t => (hbd s' hs' t).2)
    obtain ⟨k1', k2', k3'⟩ := key
    exact ⟨fun y hy => ⟨k1' hy (Or.inl rfl), k1' hy (Or.inr rfl)⟩,
      fun s' hs' t => ⟨k2' s' hs' t, k3' s' hs' t⟩⟩
  -- the base point
  have hbase : X s₀ = x₀' := by
    obtain ⟨k1', k2'⟩ := hzero s₀ hs₀2 ha₀
    rw [hP₀] at k2'
    refine p1mx_pre_base hB hDB (σ := σ) (fun y hy => ?_) (fun s' hs' t => ?_)
    · exact ⟨(k1' y hy).1.trans (hTx y hy).1, (k1' y hy).2.trans (hTx y hy).2⟩
    · exact ⟨(k2' s' hs' t).1.trans (hx' s' hs' t).1.symm,
        (k2' s' hs' t).2.trans (hx' s' hs' t).2.symm⟩
  -- the case `a ≠ 0`
  have hne : ∀ s ∈ V₂, X s ∈ N₂ → a s ≠ 0 → P1mxLow (ηB (T s)) (ηB (X s)) (σ + 1) ∧
      ∀ s' ∈ Ioo σ (glLength (P s).1 - σ), ∀ t,
        p1NGl β (P s).1 (p1NPre p1NLoc (ηB (X s))) (p1ng1Pt s' t) =
          g (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s)))
            (p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Pt s' t))) := by
    intro s hs hsP has0
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hfac s hs
    have ha' : (P s).1 ≠ 0 := fun e => has0 (f6.2 e)
    obtain ⟨ζ, hN, hζ⟩ := hadm₁ s (hV₂s hs)
    obtain ⟨ζ', hN'⟩ := hadm₂ _ hsP
    obtain ⟨o1, o2, o3⟩ := hN₃ _ hs.1.1.2.1
    have hbd := hTb s hs.2
    have hsa : ‖a s‖ < glSmall (2 * b₂ + 2) := hs.1.1.2.2
    have hp12 : ‖(P s).1‖ < 1 / 2 :=
      f4.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hR1 := lt_glLength has0 hsa
    have hR2 := lt_glLength ha' (f4.trans_le (min_le_right _ _))
    have hb0 : bf (P s) ≠ 0 := by rw [f5]; exact has0
    have hbl : ∀ s' ∈ Ioo σ (σ + 1), ∀ t, p1nsHt (p1ng1Pt s' t) ≤ Hs := fun s' hs' t =>
      ((p1ng1_ht_pt_lt _ _).2 hs'.2).le
    have hKs := hK _ f3
    have key := p1mx_pre_rel_tt hGm hβ hW hA hD hB hDB hGC hσD (p := P s) (x := x s)
      (T := T s) (n := fun k => n k s) (g := g) Hy f1 ha' hp12 hs0X hs0Y hs0X' hs0Y'
      hgc hO hOs (hBg β) hb₀' (hSol' s hs) hSn1 hσs hσh hN
      (fun s' hs' hsR t => o3 β hβ _ _ ζ hN s' hs' hsR t) hN'
      (D := p1Mob (p1ttCf k1 k2 dp (P s))) (C := p1Mob (p1ttCg k1 k2 dm (P s)))
      (p1nf4Mu (p1ttCf k1 k2 dp) (P s)).continuous
      (fun s' hs' t => p1tt_dom_neck Hy f1 hs'.1 (Or.inr hs'.2) t)
      (p1tt_conj f2 ha' hb0 (Hy.cb _ f1)) (b₂ := b₂) (by rw [f5]; linarith)
      (by linarith) (fun s' hs' t => (hKs.1 _ (hbl s' hs' t)).trans hb₂)
      (fun s' hs' t => (hKs.2 _ (hbl s' hs' t)).trans hb₂)
      (fun s' hs' t => (hbd s' hs' t).1) (fun s' hs' t => (hbd s' hs' t).2)
      (by rw [f5]
          exact p1ng1_continuous_gl (p1NEta_spec hA δ h0 hmono hD (x s)).1 hN hβ has0
            (hq12 s hs))
    rw [f5] at key
    obtain ⟨k1', k2'⟩ := key
    exact ⟨fun y hy => ⟨k1' hy (Or.inl rfl), k1' hy (Or.inr rfl)⟩, k2'⟩
  -- the neighbourhood
  set V : Set (S 0) := V₂ ∩ X ⁻¹' N₂ with hV
  have hVo : IsOpen V := hXc.isOpen_inter_preimage hV₂o hN₂o
  have hVd : IsScDomain S V := p1nsi_isScDomain hVo
  refine ⟨V, hVo, ⟨hs₀2, by rw [mem_preimage, hbase]; exact hr₀'⟩,
    fun s hs => ⟨hV₂s hs.1, hs.1.2⟩, X, hXsm.of_subset hVd inter_subset_left, hbase,
    ⟨ε, h₁, Hy, fun s hs => (hfac s hs.1).1⟩, fun s hs => ?_⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hfac s hs.1
  have hcb := Hy.cb _ f1
  rw [f5] at hcb
  refine ⟨hs.2, f4.trans_le (min_le_left _ _), f2, hcb, ?_, fun e => (hzero s hs.1 e).2,
    fun e => (hne s hs.1 hs.2 e).2⟩
  by_cases e : a s = 0
  · exact (hzero s hs.1 e).1
  · exact (hne s hs.1 hs.2 e).1

end Neck

end GWMemoir
