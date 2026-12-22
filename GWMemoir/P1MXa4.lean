import GWMemoir.P1MXa3

/-!
# The neck part of a transition for a family of sections with a free Möbius parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58), §3.1 and
Lemmas 3.14–3.17 (transitions between the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

`GWMemoir.p1ng1_lift_core` builds the lift between two ghost-bubble charts from a far part which
is given by the relation on all of the two spheres.  When one of the two charts is a corner chart
with one neck glued, the far part is a different one (it carries the other neck), and the Möbius
parameter depends on the gluing parameter of that neck.  This file proves the neck part alone:

* the source is a family `x : S → E_{u₀}` over an open set of an sc-Banach space `S`, with a gluing
  parameter `a : S → ℂ` and a free Möbius parameter `w : S → ℝ²` (`D_s(e₁) = χ⁻¹(Z(w s))`);
* the far part is any sc-smooth family `T : S → E_{u₀}`, in the blocks of a second atlas, with the
  relation `exp(η_T) = g ∘ exp(η_x) ∘ (D_s ⊔ C_s)` on the bands `σ < s < σ + 1` of the two necks;
* **`p1mx_neck`**: near the base point there is an sc-smooth family `X` which is `T` below the cut
  and satisfies `⊕_{a′} exp(η_X) = g ∘ ⊕_a exp(η_x) ∘ D_s` on the neck `σ < s < R(a′) − σ`, and the
  relations of the two sides for `a = 0`; `(a′, w) = p1mxPar Z a w s`.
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

/-- **The parameter map** `s ↦ (a′(a(s), Z(w(s))), w(s))`, `a′ = p1ncLfA`. -/
def p1mxPar {X : Type} (Z : E2 → ℂ) (a : X → ℂ) (w : X → E2) (s : X) : ℂ × E2 :=
  (p1ncLfA (a s) (Z (w s)), w s)

/-- **The relation on the bands** `σ < s < σ + 1` of the two necks: `exp(η′) = g ∘ exp(η) ∘ D` on
the main sphere and `exp(η′) = g ∘ exp(η) ∘ C` on the ghost sphere. -/
def P1mxBand (g D C : S2 → S2) (η η' : Section E2 twoSpheres) (σ : ℝ) : Prop :=
  ∀ s ∈ Ioo σ (σ + 1), ∀ t,
    p1NPre p1NLoc η' (Sum.inl (p1ng1Pt s t)) = g (p1NPre p1NLoc η (Sum.inl (D (p1ng1Pt s t)))) ∧
    p1NPre p1NLoc η' (Sum.inr (p1ng1Pt s t)) = g (p1NPre p1NLoc η (Sum.inr (C (p1ng1Pt s t))))

/-- The relations of the two sides on the necks `s > σ`, `a = 0`. -/
def P1mxSides (g D : S2 → S2) (η η' : Section E2 twoSpheres) (σ : ℝ) : Prop :=
  ∀ s, σ < s → ∀ t,
    p1NPre p1NLoc η' (Sum.inl (p1ng1Pt s t)) = g (p1NPre p1NLoc η (Sum.inl (D (p1ng1Pt s t)))) ∧
    p1NPre p1NLoc η' (Sum.inr (p1ng1Pt s t)) = g (p1NPre p1NLoc η (Sum.inr (p1ng1Pt s t)))

/-- Two sections agree below the height of `y(σ, 0)` on both spheres. -/
def P1mxLow (η η' : Section E2 twoSpheres) (σ : ℝ) : Prop :=
  ∀ y : S2, p1nsHt y < p1nsHt (p1ng1Pt σ 0) →
    η' (Sum.inl y) = η (Sum.inl y) ∧ η' (Sum.inr y) = η (Sum.inr y)

section Neck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

set_option maxHeartbeats 2000000 in
-- the assembly uses the full data of the equations of Theorem 2.57 for two atlases
include hGC hσD hδ0 hδ hW hs1 hsB hβ in
/-- **The neck part of a transition near `a = 0`.** -/
theorem p1mx_neck {g : S2 → S2} (hgs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g)
    {O : Set E2} {Ge : E2 → E2} (hOo : IsOpen O) (hGes : ContDiff ℝ ∞ Ge)
    (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source)
    (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
    {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hD' : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    {h : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ)
    (hh : ∀ x ∈ Metric.ball ((0 : ℂ), z₀) ρ, ContDiffAt ℝ ∞ h x)
    {Z : E2 → ℂ} (hZ : ContDiff ℝ ∞ Z)
    {S : ScBanach} {Us : Set (S 0)} (hUs : IsOpen Us)
    {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) Us a)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hxs : IsScSmooth Us x)
    {w : S 0 → E2} (hws : IsScSmooth (F := ScBanach.const E2) Us w)
    {s₀ : S 0} (hs₀ : s₀ ∈ Us) (ha₀ : a s₀ = 0) (hZκ : Z (w s₀) = z₀)
    (hκ : ((0 : ℂ), w s₀) ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ))
    (hadm₁ : ∀ s ∈ Us, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} (hr₀' : x₀' ∈ N₂)
    (hOg : ∀ y, φp (p1NPre p1NLoc (ηA (x s₀)) (Sum.inr y)) ∈ O)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (σ₁ : ℝ) :
    ∃ σ, σ₁ ≤ σ ∧ ∀ {U₁ : Set (S 0)}, IsOpen U₁ → s₀ ∈ U₁ →
      ∀ {T : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0}, IsScSmooth U₁ T →
      (∀ s ∈ U₁, P1mxBand g (p1Mob (p1nf4Cf h Z (p1mxPar Z a w s)))
        (p1Mob (p1ng1Cg h Z (p1mxPar Z a w s))) (ηA (x s)) (ηB (T s)) σ) →
      P1mxLow (ηB x₀') (ηB (T s₀)) (σ + 1) →
      P1mxSides g (p1Mob (p1nf4Cf h Z ((0 : ℂ), w s₀))) (ηA (x s₀)) (ηB x₀') σ →
      ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ Us ∩ U₁ ∧
        ∃ X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0, IsScSmooth V X ∧ X s₀ = x₀' ∧
        IsScSmooth (F := ScBanach.const (ℂ × E2)) V (p1mxPar Z a w) ∧
        P1ng1NeckForm h Z z₀ ρ (w s₀) (p1mxPar Z a w) V ∧
        ∀ s ∈ V, X s ∈ N₂ ∧ ‖(p1mxPar Z a w s).1‖ < η₀ ∧
          p1mxPar Z a w s ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ) ∧
          p1mxPar Z a w s ∈ p1ng1LamG h Z z₀ ρ ∧
          sdnl_cZ (a s) = h (sdnl_cZ (p1mxPar Z a w s).1, Z (w s)) ∧
          (a s = 0 ↔ (p1mxPar Z a w s).1 = 0) ∧
          P1mxLow (ηB (T s)) (ηB (X s)) (σ + 1) ∧
          (a s = 0 → P1mxSides g (p1Mob (p1nf4Cf h Z (p1mxPar Z a w s)))
            (ηA (x s)) (ηB (X s)) σ) ∧
          (a s ≠ 0 → ∀ s' ∈ Ioo σ (glLength (p1mxPar Z a w s).1 - σ), ∀ t,
            p1NGl β (p1mxPar Z a w s).1 (p1NPre p1NLoc (ηB (X s))) (p1ng1Pt s' t) =
              g (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s)))
                (p1Mob (p1nf4Cf h Z (p1mxPar Z a w s)) (p1ng1Pt s' t)))) := by
  have hGm : ContDiff ℝ ∞ (p1nexG Ge) := contDiff_p1nexG hGes
  have hs0X := hs1 (glNodeX A)
  have hs0Y := hs1 (glNodeY A)
  have hs0X' := hsB (glNodeX B)
  have hs0Y' := hsB (glNodeY B)
  have hUsd : IsScDomain S Us := p1nsi_isScDomain hUs
  -- the section with the Möbius parameter at `−e₂`
  obtain ⟨L, hL⟩ := p1mx_exists_bump hA δ h0 hmono hD hδ
  set xh : S 0 → (p1NEuSc hA δ h0 hmono hD) 0 := fun s =>
    p1mxPt hA δ h0 hmono hD L (w s) (x s) with hxh
  have hxhs : IsScSmooth Us xh := by
    have h1 : IsScSmooth (F := (ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)) Us
        (fun s => (w s, x s)) := hws.scPair hUsd hxs
    exact IsScSmooth.comp hUsd (isScDomain_univ _)
      ((p1mxSet hA δ h0 hmono hD L).isScSmooth (isScDomain_univ _)) h1 (mapsTo_univ _ _)
  set vE : (p1NEuSc hA δ h0 hmono hD) 0 → E2 := fun y => p1mxEv hA δ h0 hmono hD 0 y
    with hvE
  have hvEx : ∀ s, vE (xh s) = w s := fun s => p1mxPt_ev hL _ _
  have hvs : IsScSmooth (F := ScBanach.const E2) univ vE :=
    (p1mxEv hA δ h0 hmono hD).isScSmooth (isScDomain_univ _)
  have hvc : ContinuousOn vE univ := (p1mxEv hA δ h0 hmono hD 0).continuous.continuousOn
  have hghost : ∀ s y, ηA (xh s) (Sum.inr y) = ηA (x s) (Sum.inr y) := fun s y =>
    p1mxPt_ghost hL _ _ y
  have hmain : ∀ s y, 0 ≤ p1nsHt y → ηA (xh s) (Sum.inl y) = ηA (x s) (Sum.inl y) :=
    fun s y hy => p1mxPt_main hL _ _ hy
  have hEgh : ∀ s y, p1NPre p1NLoc (ηA (xh s)) (Sum.inr y) = p1NPre p1NLoc (ηA (x s)) (Sum.inr y) :=
    fun s y => congrArg (fun v : E2 => p1NLoc.ex ⟨p1NFold (Sum.inr y), v⟩) (hghost s y)
  have hEma : ∀ s {y}, 0 ≤ p1nsHt y →
      p1NPre p1NLoc (ηA (xh s)) (Sum.inl y) = p1NPre p1NLoc (ηA (x s)) (Sum.inl y) :=
    fun s y hy => congrArg (fun v : E2 => p1NLoc.ex ⟨p1NFold (Sum.inl y), v⟩) (hmain s y hy)
  obtain ⟨b, hb, hBg, hb₀⟩ := p1ng1_exists_bg hA δ h0 hmono hs0X hs0Y hδ
  have hb₀' : ∀ j : Fin 2, (p1nexQk δ h0 hmono j 0 b).1 = 0 ∧
      (p1nexQk δ h0 hmono j 0 b).2.2 = 0 ∧ ∃ wb : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0),
        qP δ h0 hmono 0 wb = (p1nexQk δ h0 hmono j 0 b).2.1 ∧
          ∀ᵐ y ∂cyl, 1 < y.1 → (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) wb : ℝ × ℝ → ℝ) y =
            p1nf2Bg (p1nexCast j) y := fun j => (hb₀ j).2
  obtain ⟨ρv, hρv, M, hM, h₁, hh₁, hall⟩ := p1ng1_neck_lift_sol hA hGm hβ hβ δ h0 hmono hD hW b
    hδ0 hb hz0 hD' hl hρ hIB hZ hZκ isOpen_univ hvc hvs
  obtain ⟨Sn, hSn1, hSn⟩ := p1ng1_exists_nbhd hA δ h0 hmono hD (fun j => (hs1 j).ge) hOo (xh s₀)
    (fun y => by rw [hEgh]; exact hOg y)
  obtain ⟨N₃, hN₃, hN₃o, h0N₃⟩ := eventually_nhds_iff.1 hSn
  set σ : ℝ := max σ₁ (max (h₁ + Sn) (saSig hGC)) with hσdef
  have hσ1 : σ₁ ≤ σ := le_max_left _ _
  have hσh : h₁ + Sn ≤ σ := (le_max_left _ _).trans (le_max_right _ _)
  have hσs : saSig hGC ≤ σ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨σ, hσ1, fun {U₁} hU₁ hs₀₁ {T} hTs hTb hTx hx' => ?_⟩
  set Hs : ℝ := p1nsHt (p1ng1Pt (σ + 1) 0) with hHs
  have hHs1 : Hs < 1 := p1ng1_ht_pt_lt_one _
  obtain ⟨hΛo, hcf⟩ := p1nf4_cf_hcf (h := h) (Z := Z) Metric.isOpen_ball hh hZ
  obtain ⟨hΛgo, hcg⟩ := p1ng1_cg_hcg (h := h) (Z := Z) hIB hZ
  obtain ⟨hκg, hcg0⟩ := p1ng1_cg_zero (h := h) (Z := Z) hIB (v := w s₀)
    (by rw [hZκ, dist_self]; exact hρ)
  -- the heights of the domain maps on the bands
  obtain ⟨H₁, hH₁1, hH₁⟩ := p1ng1_exists_height (f := p1Mob (p1nf4Cf h Z ((0 : ℂ), w s₀)))
    (p1nf4Mu (p1nf4Cf h Z) ((0 : ℂ), w s₀)).continuous
    (fun y hy => p1ng1_dom_zero_pt2 hIB hκ hy) hHs1
  set Hh : ℝ := max H₁ ((1 + Hs) / 2) with hHh
  have hHh1 : Hh < 1 := max_lt hH₁1 (by linarith)
  obtain ⟨b₂, hb₂⟩ := p1ng1_exists_ht_gt hHh1
  have hnear := (p1ng1_ht_near hcf hκ (H' := Hs) (H := Hh)
    (fun y hy => (hH₁ y hy).trans_le (le_max_left _ _))).and
    (p1ng1_ht_near hcg hκg (H' := Hs) (H := Hh) (fun y hy => by
      rw [p1nf4Mu_apply, hcg0]
      exact lt_of_le_of_lt hy (lt_of_lt_of_le (by linarith) (le_max_right _ _))))
  obtain ⟨K, hK, hKo, hK0⟩ := eventually_nhds_iff.1 hnear
  -- the neighbourhood of the parameters
  set η₁ : ℝ := min η₀ (glSmall (2 * σ + 5)) with hη₁
  have hη₁0 : 0 < η₁ := lt_min hη₀ (glSmall_pos _)
  set L₀ : Set (ℂ × E2) := (p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ) ∩ K) ∩
    (p1ng1LamG h Z z₀ ρ ∩ ({κ | ‖κ.1‖ < η₁} ∩
      ({κ | ‖sdnl_cZ κ.1‖ < ρ / 4} ∩ {κ | ‖Z κ.2 - z₀‖ < ρ / 4}))) with hL₀
  have hL₀o : IsOpen L₀ := by
    refine (hΛo.inter hKo).inter (hΛgo.inter ((isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt ?_ continuous_const).inter (isOpen_lt ?_ continuous_const))))
    · exact continuous_norm.comp (sdnl_contDiff_cZ.continuous.comp continuous_fst)
    · exact continuous_norm.comp ((hZ.continuous.comp continuous_snd).sub continuous_const)
  have hL₀0 : ((0 : ℂ), w s₀) ∈ L₀ := by
    refine ⟨⟨hκ, hK0⟩, hκg, ?_, ?_, ?_⟩
    · change ‖(0 : ℂ)‖ < η₁; rw [norm_zero]; exact hη₁0
    · change ‖sdnl_cZ 0‖ < ρ / 4; rw [sdnl_cZ_zero, norm_zero]; positivity
    · change ‖Z (w s₀) - z₀‖ < ρ / 4; rw [hZκ, sub_self, norm_zero]; positivity
  obtain ⟨ρ₁, hρ₁, ε, hε, Hy, U, hUo, hUd, hU0, hUp, hPc, hPs, hNs, hSol⟩ :=
    hall h₁ le_rfl L₀ hL₀o hL₀0
  -- the family of the pairs `(a, x̂)`
  set q : S 0 → ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 := fun s => (a s, xh s)
    with hq
  have hqs : IsScSmooth Us q := has.scPair hUsd hxhs
  have hqc : ContinuousOn q Us := hqs.isSc1.isSc0.continuousOn_base
  have hparq : ∀ s, p1nexPar Z vE (q s) = p1mxPar Z a w s := fun s => by
    change (p1ncLfA (a s) (Z (vE (xh s))), vE (xh s)) = _
    rw [hvEx]; rfl
  have hpar0 : p1mxPar Z a w s₀ = ((0 : ℂ), w s₀) := by
    rw [p1mxPar, ha₀, p1ncLfA_zero]
  have hq0U : q s₀ ∈ U := by
    have : q s₀ = ((0 : ℂ), xh s₀) := Prod.ext ha₀ rfl
    rw [this]
    exact hU0 _ (mem_univ _) (by rw [hvEx, sub_self, norm_zero]; exact hρ₁)
  have hUdom : IsScDomain ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) U :=
    p1nsi_isScDomain hUo
  set n : Fin p1mcN → S 0 → (scPair δ h0 hmono) 0 := fun k s =>
    p1nexNkE hA hGm hβ δ h0 hmono hD hW b (h257_Φ δ h0 hmono hβ hβ (p1ncLfData Hy))
      (p1nexPar Z vE) (p1nexCast.symm k) (q s) with hn
  have hh₁0 : 0 ≤ h₁ := Hy.h_pos.le
  set P : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0 := fun s =>
    p1ng1Pre hB δ h0 hmono hDB hGC hσD hσs hh₁0 (p1ng1Bg δ h0 hmono b) (T s) (fun k => n k s)
    with hP
  -- the first neighbourhood
  set V₂ : Set (S 0) := (Us ∩ q ⁻¹' (U ∩ {p | p.2 ∈ N₃ ∧ ‖p.1‖ < glSmall (2 * b₂ + 2)})) ∩ U₁
    with hV₂
  have hV₂o : IsOpen V₂ := by
    refine (hqc.isOpen_inter_preimage hUs (hUo.inter ?_)).inter hU₁
    exact (hN₃o.preimage continuous_snd).inter
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
  have hs₀2 : s₀ ∈ V₂ := by
    refine ⟨⟨hs₀, hq0U, h0N₃, ?_⟩, hs₀₁⟩
    change ‖a s₀‖ < _
    rw [ha₀, norm_zero]; exact glSmall_pos _
  have hV₂d : IsScDomain S V₂ := p1nsi_isScDomain hV₂o
  have hV₂s : V₂ ⊆ Us := fun s hs => hs.1.1
  have hqV : MapsTo q V₂ U := fun s hs => hs.1.2.1
  have hPsm : IsScSmooth V₂ P :=
    p1ng1_pre_smooth hB δ h0 hmono hDB hGC hσD hσs hh₁0 (fun k => (hb₀ _).1) hV₂d
      (hTs.of_subset hV₂d fun s hs => hs.2)
      (fun k => (hNs _).comp hV₂d hUdom (hqs.of_subset hV₂d hV₂s) hqV)
  have hPc' : ContinuousOn P V₂ := hPsm.isSc1.isSc0.continuousOn_base
  have hPars : IsScSmooth (F := ScBanach.const (ℂ × E2)) V₂ (p1mxPar Z a w) :=
    (hPs.comp hV₂d hUdom (hqs.of_subset hV₂d hV₂s) hqV).congr hV₂d fun s _ => hparq s
  -- the facts on `V₂`
  have hfac : ∀ s ∈ V₂, p1mxPar Z a w s ∈ tr257_dom ε (Metric.ball (w s₀) ρv) ∧
      p1mxPar Z a w s ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ) ∧
      p1mxPar Z a w s ∈ p1ng1LamG h Z z₀ ρ ∧ ‖(p1mxPar Z a w s).1‖ < η₁ ∧
      ‖sdnl_cZ (p1mxPar Z a w s).1‖ < ρ / 4 ∧ ‖Z (p1mxPar Z a w s).2 - z₀‖ < ρ / 4 ∧
      p1nexB h Z (p1mxPar Z a w s) = a s ∧ (a s ≠ 0 → (p1mxPar Z a w s).1 ≠ 0) ∧
      (a s = 0 → (p1mxPar Z a w s).1 = 0) ∧ p1mxPar Z a w s ∈ K := fun s hs => by
    obtain ⟨-, a2, ⟨⟨a3, a3'⟩, a4, a5, a6, a7⟩, a8, a9⟩ := hUp (q s) (hqV hs)
    rw [hparq] at a2 a3 a3' a4 a5 a6 a7 a8 a9
    rw [← hvEx s₀]
    refine ⟨by rw [hvEx]; exact a2, a3, a4, a5, a6, a7, a8, a9, fun hq0 => ?_, a3'⟩
    change p1ncLfA (a s) (Z (w s)) = 0
    rw [hq0, p1ncLfA_zero]
  have hSol' : ∀ s ∈ V₂, ∀ k : Fin 2, tr257_Solves δ h0 hmono hβ hβ
      (h257_α h₁ (p1mxPar Z a w s).1) (p1nexB h Z (p1mxPar Z a w s))
      (tr257_cylMap fun z => p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
        (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z) (p1mxPar Z a w s) (z + h₁))
      (tr257_cylMap fun z => p1ncLfNm (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
        (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSm h) Z) (p1mxPar Z a w s) (z - h₁))
      (p1nexQk δ h0 hmono k 0 (p1ndtXi hGm hβ δ h0 hmono hW
        (p1nexB h Z (p1mxPar Z a w s), p1nexNB δ h0 hmono 0 (xh s).1 + b)))
      (n (p1nexCast k) s) := by
    intro s hs k
    have := hSol (q s) (hqV hs) k
    rw [(hfac s hs).2.2.2.2.2.2.1]
    rw [hn]
    simp only [Equiv.symm_apply_apply]
    rw [← hparq]
    exact this
  -- the reading at the node
  have hadmh : ∀ s ∈ Us, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧
      P1NGluNeck 1 (δ 0) (ηA (xh s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4 := fun s hs => by
    obtain ⟨ζ, h1, h2⟩ := hadm₁ s hs
    exact ⟨ζ, h1, p1mx_neck_congr h1 (hghost s) (hmain s), h2⟩
  -- the inverse neck map
  have hDne : ∀ s ∈ V₂, a s ≠ 0 → ∀ s' ∈ Ioo (h₁ + Sn) (glLength (p1mxPar Z a w s).1 - (h₁ + Sn)),
      ∀ t, ∃ s'' t'', Sn ≤ s'' ∧ s'' ≤ glLength (a s) - Sn ∧
        p1Mob (p1nf4Cf h Z (p1mxPar Z a w s)) (p1ng1Pt s' t) = p1ng1Pt s'' t'' := by
    intro s hs has0 s' hs' t
    obtain ⟨f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hfac s hs
    have ha' := f9 has0
    obtain ⟨hlen, -⟩ := p1nf2_len Hy f2 ha'
    have hs2 : s' - h₁ ∈ Ioo Sn (glLength (h257_α h₁ (p1mxPar Z a w s).1) - Sn) := by
      rw [hlen] at hs'; exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    obtain ⟨r1, r2⟩ := p1ng1_re_bounds Hy f2 ha' hSn1 (y := (s' - h₁, t)) hs2
    rw [f8] at r2
    have := p1ng1_dom_neck hρ hIB hh hZ Hy f2 f6 f7.le f3 (s := s' - h₁) (by linarith [hs2.1])
      (Or.inr (by linarith [hs2.2])) t
    rw [sub_add_cancel] at this
    exact ⟨_, _, r1, r2, this⟩
  have hDz : ∀ s ∈ V₂, a s = 0 → ∀ s', h₁ + Sn < s' →
      ∀ t, ∃ s'' t'', Sn ≤ s'' ∧
        p1Mob (p1nf4Cf h Z (p1mxPar Z a w s)) (p1ng1Pt s' t) = p1ng1Pt s'' t'' := by
    intro s hs has0 s' hs' t
    obtain ⟨f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hfac s hs
    have r1 := p1ng1_re_zero Hy f2 (f10 has0) (y := (s' - h₁, t)) (by simp only; linarith)
    have := p1ng1_dom_neck hρ hIB hh hZ Hy f2 f6 f7.le f3 (s := s' - h₁) (by linarith)
      (Or.inl (f10 has0)) t
    rw [sub_add_cancel] at this
    exact ⟨_, _, (by linarith : Sn ≤ s' - h₁).trans r1, this⟩
  have hC0 : ∀ s ∈ V₂, a s = 0 → ∀ y, p1Mob (p1ng1Cg h Z (p1mxPar Z a w s)) y = y := by
    intro s hs has0
    obtain ⟨f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hfac s hs
    have e : p1mxPar Z a w s = ((0 : ℂ), w s) := Prod.ext (f10 has0) rfl
    have f4' := f4.1
    rw [e] at f4' ⊢
    change dist ((sdnl_cZ 0, Z (w s)) : ℂ × ℂ) _ < ρ at f4'
    rw [sdnl_cZ_zero] at f4'
    exact (p1ng1_cg_zero (h := h) (Z := Z) hIB (v := w s) f4').2
  -- the case `a = 0`
  have hzero : ∀ s ∈ V₂, a s = 0 → P1mxLow (ηB (T s)) (ηB (P s)) (σ + 1) ∧
      P1mxSides g (p1Mob (p1nf4Cf h Z (p1mxPar Z a w s))) (ηA (x s)) (ηB (P s)) σ := by
    intro s hs has0
    obtain ⟨f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hfac s hs
    obtain ⟨ζ, -, hN, hζ⟩ := hadmh s hs.1.1
    obtain ⟨o1, o2, -⟩ := hN₃ _ hs.1.2.2.1
    have hbd := hTb s hs.2
    have key := p1mx_pre_zero hGm hβ hW hA hD hB hDB hGC hσD (p := p1mxPar Z a w s) (x := xh s)
      (T := T s) (n := fun k => n k s) (g := g) Hy f2 (f10 has0) hs0X hs0Y hs0X' hs0Y' hBg hb₀'
      (hSol' s hs) hgs.continuous hO hOs hSn1 o2 (fun s _ t => o1 _) hσs hσh hN hζ
      (D := p1Mob (p1nf4Cf h Z (p1mxPar Z a w s)))
      (p1nf4Mu (p1nf4Cf h Z) (p1mxPar Z a w s)).continuous
      (fun s' hs' t => p1ng1_dom_neck hρ hIB hh hZ Hy f2 f6 f7.le f3 (s := s') (by linarith)
        (Or.inl (f10 has0)) t)
      (fun s' hs' t => by
        obtain ⟨s'', t'', r1, r2⟩ := hDz s hs has0 s' (by linarith [hs'.1]) t
        rw [r2, hEma s (p1mx_ht_pt (hSn1.trans r1) _), ← r2]
        exact (hbd s' hs' t).1)
      (fun s' hs' t => by
        rw [hEgh s]
        have := (hbd s' hs' t).2
        rwa [hC0 s hs has0] at this)
    obtain ⟨k1, k2, k3⟩ := key
    refine ⟨fun y hy => ⟨k1 hy (Or.inl rfl), k1 hy (Or.inr rfl)⟩, fun s' hs' t => ⟨?_, ?_⟩⟩
    · obtain ⟨s'', t'', r1, r2⟩ := hDz s hs has0 s' (by linarith) t
      have := k2 s' hs' t
      rw [r2, hEma s (p1mx_ht_pt (hSn1.trans r1) _), ← r2] at this
      exact this
    · have := k3 s' hs' t
      rwa [hEgh s] at this
  -- the base point
  have hbase : P s₀ = x₀' := by
    obtain ⟨k1, k2⟩ := hzero s₀ hs₀2 ha₀
    rw [hpar0] at k2
    refine p1mx_pre_base hB hDB (σ := σ) (fun y hy => ?_) (fun s' hs' t => ?_)
    · exact ⟨(k1 y hy).1.trans (hTx y hy).1, (k1 y hy).2.trans (hTx y hy).2⟩
    · exact ⟨(k2 s' hs' t).1.trans (hx' s' hs' t).1.symm,
        (k2 s' hs' t).2.trans (hx' s' hs' t).2.symm⟩
  -- the case `a ≠ 0`
  have hne : ∀ s ∈ V₂, P s ∈ N₂ → a s ≠ 0 → P1mxLow (ηB (T s)) (ηB (P s)) (σ + 1) ∧
      ∀ s' ∈ Ioo σ (glLength (p1mxPar Z a w s).1 - σ), ∀ t,
        p1NGl β (p1mxPar Z a w s).1 (p1NPre p1NLoc (ηB (P s))) (p1ng1Pt s' t) =
          g (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s)))
            (p1Mob (p1nf4Cf h Z (p1mxPar Z a w s)) (p1ng1Pt s' t))) := by
    intro s hs hsP has0
    obtain ⟨f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hfac s hs
    have ha' := f9 has0
    obtain ⟨ζ, hNx, hN, hζ⟩ := hadmh s hs.1.1
    obtain ⟨ζ', hN'⟩ := hadm₂ _ hsP
    obtain ⟨o1, o2, o3⟩ := hN₃ _ hs.1.2.2.1
    have hbd := hTb s hs.2
    have hsa : ‖a s‖ < glSmall (2 * b₂ + 2) := hs.1.2.2.2
    have hp12 : ‖(p1mxPar Z a w s).1‖ < 1 / 2 :=
      f5.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hq12 : ‖a s‖ < 1 / 2 := hsa.trans_le (min_le_left _ _)
    have hR1 := lt_glLength has0 hsa
    have hR2 := lt_glLength ha' (f5.trans_le (min_le_right _ _))
    have hb0 : p1nexB h Z (p1mxPar Z a w s) ≠ 0 := by rw [f8]; exact has0
    have hbl : ∀ s' ∈ Ioo σ (σ + 1), ∀ t, p1nsHt (p1ng1Pt s' t) ≤ Hs := fun s' hs' t =>
      ((p1ng1_ht_pt_lt _ _).2 hs'.2).le
    have hKs := hK _ f11
    have key := p1mx_pre_rel hGm hβ hW hA hD hB hDB hGC hσD (p := p1mxPar Z a w s) (x := xh s)
      (T := T s) (n := fun k => n k s) (g := g) Hy f2 ha' hp12 hs0X hs0Y hs0X' hs0Y'
      hgs.continuous hO hOs (hBg β) hb₀' (hSol' s hs) hSn1 hσs hσh hN
      (fun s' hs' hsR t => o3 β hβ _ _ ζ hN s' hs' hsR t) hN'
      (D := p1Mob (p1nf4Cf h Z (p1mxPar Z a w s))) (C := p1Mob (p1ng1Cg h Z (p1mxPar Z a w s)))
      (p1nf4Mu (p1nf4Cf h Z) (p1mxPar Z a w s)).continuous
      (fun s' hs' t => p1ng1_dom_neck hρ hIB hh hZ Hy f2 f6 f7.le f3 hs'.1 (Or.inr hs'.2) t)
      (p1ng1_conj hρ hIB Hy f2 f6 f7.le f3 ha' hb0) (b₂ := b₂) (by rw [f8]; linarith)
      (by linarith) (fun s' hs' t => (hKs.1 _ (hbl s' hs' t)).trans hb₂)
      (fun s' hs' t => (hKs.2 _ (hbl s' hs' t)).trans hb₂)
      (fun s' hs' t => by
        obtain ⟨s'', t'', r1, r2, r3⟩ := hDne s hs has0 s'
          ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ t
        rw [r3, hEma s (p1mx_ht_pt (hSn1.trans r1) _), ← r3]
        exact (hbd s' hs' t).1)
      (fun s' hs' t => by rw [hEgh s]; exact (hbd s' hs' t).2)
      (by rw [f8]
          exact p1ng1_continuous_gl (p1NEta_spec hA δ h0 hmono hD (xh s)).1 hN hβ has0 hq12)
    rw [f8] at key
    obtain ⟨k1, k2⟩ := key
    refine ⟨fun y hy => ⟨k1 hy (Or.inl rfl), k1 hy (Or.inr rfl)⟩, fun s' hs' t => ?_⟩
    obtain ⟨s'', t'', r1, r2, r3⟩ := hDne s hs has0 s'
      ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ t
    have := k2 s' hs' t
    rw [r3, p1mx_gl_congr hNx hN β (a s) (hSn1.trans r1), ← r3] at this
    exact this
  -- the neighbourhood
  set V : Set (S 0) := V₂ ∩ P ⁻¹' N₂ with hV
  have hVo : IsOpen V := hPc'.isOpen_inter_preimage hV₂o hN₂o
  have hVd : IsScDomain S V := p1nsi_isScDomain hVo
  refine ⟨V, hVo, ⟨hs₀2, by rw [mem_preimage, hbase]; exact hr₀'⟩,
    fun s hs => ⟨hs.1.1.1, hs.1.2⟩, P, hPsm.of_subset hVd inter_subset_left, hbase,
    hPars.of_subset hVd inter_subset_left, ⟨ρv, ε, h₁, M, Hy, fun s hs => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨f2, -, -, -, f6, f7, -⟩ := hfac s hs.1
    exact ⟨f2, f6, f7.le⟩
  obtain ⟨f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hfac s hs.1
  have hcq : sdnl_cZ (a s) = h (sdnl_cZ (p1mxPar Z a w s).1, Z (w s)) := by
    have := p1ney_cZ_B hρ hIB Hy f2 f6.le f7.le
    rw [f8] at this
    exact this
  refine ⟨hs.2, f5.trans_le (min_le_left _ _), f3, f4, hcq,
    ⟨f10, fun e => by_contra fun h' => f9 h' e⟩, ?_, fun e => (hzero s hs.1 e).2,
    fun e => (hne s hs.1 hs.2 e).2⟩
  by_cases e : a s = 0
  · exact (hzero s hs.1 e).1
  · exact (hne s hs.1 hs.2 e).1

end Neck

end GWMemoir
