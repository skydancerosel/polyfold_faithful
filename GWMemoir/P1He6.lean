import GWMemoir.P1He5

/-!
# The lift near one neck, for a target map depending on the parameter and on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and Lemmas 3.14–3.17 (transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

In a transition between charts at the centres `y ↦ M_{c(y)}(u₀(y))`, `y ↦ M_{c'(y)}(u₀(y))` the
change of the target is `g_{κ,y} = M_{c'(y)}⁻¹ ∘ M_{c(N_κ y)}`.  It depends on the parameter and on
the point `y`, and it is one map `g` for `y` near the node.

* `P1heNear`: two families of target maps, for the two spheres, equal to `g` near the node;
* **`p1he_lift_core`**: the lift `X(s)` with
  `exp(η_{X(s)}) = G^±_{λ(s),·} ∘ exp(η_{x(s)}) ∘ D^±` on both spheres for `a(s) = 0`, and with the
  corresponding relation of the glued maps for `a(s) ≠ 0`.  The families `G^±` depend on a further
  finite dimensional parameter `λ(s)`; for `λ = P` it is the parameter of the domain maps.
* `P1heLiftCore`, **`p1he_liftCore`**: the case `λ = P` as one statement.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- **The families of target maps for the two spheres**: smooth in the parameter, the point and the
value, for the parameters in the open set `Λ`, and equal to the smooth map `g` near the node. -/
structure P1heNear {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (g : S2 → S2)
    (Gm Gg : Q → S2 → S2 → S2) (Λ : Set Q) : Prop where
  g_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g
  isOpen : IsOpen Λ
  main_smooth : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
    (fun q : Q × S2 × S2 => Gm q.1 q.2.1 q.2.2) (κ, y, w)
  ghost_smooth : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
    (fun q : Q × S2 × S2 => Gg q.1 q.2.1 q.2.2) (κ, y, w)
  near : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ κ ∈ Λ, ∀ w, Gm κ y w = g w ∧ Gg κ y w = g w

/-- A family smooth in `(κ, y, w)`, with a further parameter on which it does not depend. -/
lemma p1he_smooth_snd {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {G : Q → S2 → S2 → S2} {κ : P × Q} {y w : S2}
    (h : ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Q × S2 × S2 => G q.1 q.2.1 q.2.2) (κ.2, y, w)) :
    ContMDiffAt (𝓘(ℝ, P × Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : (P × Q) × S2 × S2 => G q.1.2 q.2.1 q.2.2) (κ, y, w) := by
  have h1 : ContMDiffAt (𝓘(ℝ, P × Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, Q) ∞
      (fun q : (P × Q) × S2 × S2 => q.1.2) (κ, y, w) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, P × Q)) (g := fun q : P × Q => q.2) (κ, y, w)
      contDiff_snd.contMDiff.contMDiffAt contMDiffAt_fst
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))
    (g := fun q : Q × S2 × S2 => G q.1 q.2.1 q.2.2)
    (f := fun q : (P × Q) × S2 × S2 => (q.1.2, q.2)) (κ, y, w) h (h1.prodMk contMDiffAt_snd)

/-- A family of Möbius maps with a further parameter on which it does not depend. -/
lemma p1he_smooth_fst {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {cf : P → p1Conf3} {κ : P × Q} (h : ContMDiffAt 𝓘(ℝ, P) p1I3 ∞ cf κ.1) :
    ContMDiffAt 𝓘(ℝ, P × Q) p1I3 ∞ (fun q : P × Q => cf q.1) κ :=
  ContMDiffAt.comp (I' := 𝓘(ℝ, P)) (g := cf) (f := fun q : P × Q => q.1) κ h
    contDiff_fst.contMDiff.contMDiffAt

section Core

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGA : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

set_option maxHeartbeats 2000000 in
-- the far part and the neck part are combined for two atlases
include hGA hGC hσD hδ0 hδ hW hs1 hsB hβ in
/-- **The lift near `a = 0` for two atlases, general neck coefficients and target maps depending on
a parameter and on the point.** -/
theorem p1he_lift_core {g : S2 → S2} {Gm Gg : Q → S2 → S2 → S2} {Λ : Set Q}
    (HG : P1heNear g Gm Gg Λ)
    {w₀ : W} {bf k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} {Vw : Set W}
    (HC : P1tc1Coef w₀ bf k1 k2 dp dm M Vw)
    {S : ScBanach} {Us : Set (S 0)} (hUs : IsOpen Us)
    {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) Us a)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hxs : IsScSmooth Us x)
    {P : S 0 → ℂ × W} (hPs : IsScSmooth (F := ScBanach.const (ℂ × W)) Us P)
    {l : S 0 → Q} (hls : IsScSmooth (F := ScBanach.const Q) Us l)
    (hPb : ∀ s ∈ Us, bf (P s) = a s) (hPz : ∀ s ∈ Us, a s = 0 ↔ (P s).1 = 0)
    {s₀ : S 0} (hs₀ : s₀ ∈ Us) (hP₀ : P s₀ = ((0 : ℂ), w₀)) (hl₀ : l s₀ ∈ Λ)
    (hpt : ∀ s ∈ Us, Gm (l s) (pt 1) (p1NPre p1NLoc (ηA (x s))
      (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) (pt 1)))) = pt 1)
    (hadm₁ : ∀ s ∈ Us, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} (hr₀' : x₀' ∈ N₂)
    (hrel : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inl y) = Gm (l s₀) y
      (p1NPre p1NLoc (ηA (x s₀)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀)) y))))
    (hrelg : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inr y) = Gg (l s₀) y
      (p1NPre p1NLoc (ηA (x s₀)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)) y))))
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ Us ∧
      ∃ X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0, IsScSmooth V X ∧ X s₀ = x₀' ∧
        P1tc1NeckForm bf k1 k2 dp dm M Vw P V ∧
        ∀ s ∈ V, (X s ∈ N₂ ∧ l s ∈ Λ) ∧ ‖(P s).1‖ < η₀ ∧ P s ∈ p1ttLa k1 k2 ∧
          sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (dm (P s) - dp (P s))) * sdnl_cZ (P s).1 ∧
          (a s = 0 → ∀ y, p1NPre p1NLoc (ηB (X s)) (Sum.inl y) = Gm (l s) y
              (p1NPre p1NLoc (ηA (x s)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) y))) ∧
            p1NPre p1NLoc (ηB (X s)) (Sum.inr y) = Gg (l s) y
              (p1NPre p1NLoc (ηA (x s)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P s)) y)))) ∧
          (a s ≠ 0 →
            (∀ y, (y = -pt 2 ∨ nodeSec_b β (glLength (P s).1) (nodeU_chart y) = 1) →
              p1NGl β (P s).1 (p1NPre p1NLoc (ηB (X s))) y = Gm (l s) y
                (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s))) (p1Mob (p1ttCf k1 k2 dp (P s)) y))) ∧
            (∀ y, ¬ (y = -pt 2 ∨ nodeSec_b β (glLength (P s).1) (nodeU_chart y) = 1) →
              p1NGl β (P s).1 (p1NPre p1NLoc (ηB (X s))) y =
                Gg (l s) (p1ng1Inv (nodeSa_c (P s).1) y)
                (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s))) (p1Mob (p1ttCf k1 k2 dp (P s)) y))) ∧
            ∀ y, p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Inv (nodeSa_c (P s).1) y) =
              p1ng1Inv (nodeSa_c (a s)) (p1Mob (p1ttCg k1 k2 dm (P s)) y)) := by
  have hUsd : IsScDomain S Us := p1nsi_isScDomain hUs
  have hκ : ((0 : ℂ), w₀) ∈ p1ttLa k1 k2 := p1ttLa_zero rfl
  have hcA : ∀ x, Continuous (p1NPre p1NLoc (ηA x)) := fun x =>
    p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x).1
  have hcB : ∀ x, Continuous (p1NPre p1NLoc (ηB x)) := fun x =>
    p1ng1_continuous_pre (p1NEta_spec hB δ h0 hmono hDB x).1
  have hcg2 : p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)) (pt 2) = pt 2 := by
    rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at rfl
  -- the points where the families are `g`
  obtain ⟨hg, hhg, hnear⟩ := p1ng1_ht_nhds HG.near
  obtain ⟨b₀, hb₀⟩ := p1ng1_exists_ht_gt hhg
  have hgn : g (p1NPre p1NLoc (ηA (x s₀)) (Sum.inr (pt 2))) ∈ (φp).source := by
    have h := hrelg (pt 2)
    rw [hcg2, (HG.near.self_of_nhds _ hl₀ _).2] at h
    rw [← h]
    exact p1ng1_inr_source _ _
  -- the neck part
  obtain ⟨σ, hσ, hneck⟩ := p1he_neck hA hD hs1 hB hDB hGC hσD hsB hδ0 hδ hW hβ HG.g_smooth HC hUs
    has hxs hPs hPb hPz hs₀ hP₀ hadm₁ hN₂o hadm₂ hr₀' hgn hη₀ b₀
  have hgσ : ∀ κ ∈ Λ, ∀ s', σ < s' → ∀ t w, Gm κ (p1ng1Pt s' t) w = g w ∧
      Gg κ (p1ng1Pt s' t) w = g w := fun κ hκ' s' hs' t w =>
    hnear _ (hb₀.trans ((p1ng1_ht_pt_lt _ _).2 (hσ.trans_lt hs'))) κ hκ' w
  -- heights and the cut-off
  set Hs : ℝ := p1nsHt (p1ng1Pt (σ + 1) 0) with hHs
  have hHs1 : Hs < 1 := p1ng1_ht_pt_lt_one _
  set Ha : ℝ := max (19 / 20) Hs with hHa
  have hHa1 : Ha < 1 := max_lt (by norm_num) hHs1
  set H' : ℝ := (1 + Ha) / 2 with hH'
  have hH'1 : H' < 1 := by rw [hH']; linarith
  obtain ⟨hΛo, hcf, hcg⟩ := p1tt_families HC.k1_smooth HC.k2_smooth HC.dp_smooth HC.dm_smooth
  obtain ⟨H₁, hH₁1, hH₁⟩ := p1ng1_exists_height (f := p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀)))
    (p1nf4Mu (p1ttCf k1 k2 dp) ((0 : ℂ), w₀)).continuous
    (fun y hy => p1tt_cf_zero_pt2 rfl hy) hH'1
  obtain ⟨H₂, hH₂1, hH₂⟩ := p1ng1_exists_height (f := p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)))
    (p1nf4Mu (p1ttCg k1 k2 dm) ((0 : ℂ), w₀)).continuous
    (fun y hy => p1tc1_cg_zero_pt2 rfl hy) hH'1
  -- the families over the product of the parameter spaces
  set cf : (ℂ × W) × Q → p1Conf3 := fun q => p1ttCf k1 k2 dp q.1 with hcfd
  set cg : (ℂ × W) × Q → p1Conf3 := fun q => p1ttCg k1 k2 dm q.1 with hcgd
  set gf : (ℂ × W) × Q → S2 → S2 → S2 := fun q => Gm q.2 with hgfd
  set gh : (ℂ × W) × Q → S2 → S2 → S2 := fun q => Gg q.2 with hghd
  set La : Set ((ℂ × W) × Q) := p1ttLa k1 k2 ×ˢ Λ with hLa
  have hLao : IsOpen La := hΛo.prod HG.isOpen
  have hcf' : ∀ κ ∈ La, ContMDiffAt 𝓘(ℝ, (ℂ × W) × Q) p1I3 ∞ cf κ := fun κ hκ' =>
    p1he_smooth_fst (hcf _ hκ'.1)
  have hcg' : ∀ κ ∈ La, ContMDiffAt 𝓘(ℝ, (ℂ × W) × Q) p1I3 ∞ cg κ := fun κ hκ' =>
    p1he_smooth_fst (hcg _ hκ'.1)
  have hgf : ∀ κ ∈ La, ∀ y w, ContMDiffAt (𝓘(ℝ, (ℂ × W) × Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))
      𝓘(ℝ, E2) ∞ (fun q : ((ℂ × W) × Q) × S2 × S2 => gf q.1 q.2.1 q.2.2) (κ, y, w) :=
    fun κ hκ' y w => p1he_smooth_snd (HG.main_smooth _ hκ'.2 y w)
  have hgh : ∀ κ ∈ La, ∀ y w, ContMDiffAt (𝓘(ℝ, (ℂ × W) × Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))
      𝓘(ℝ, E2) ∞ (fun q : ((ℂ × W) × Q) × S2 × S2 => gh q.1 q.2.1 q.2.2) (κ, y, w) :=
    fun κ hκ' y w => p1he_smooth_snd (HG.ghost_smooth _ hκ'.2 y w)
  set κf : S 0 → (ℂ × W) × Q := fun s => (P s, l s) with hκf
  have hκf0 : κf s₀ = (((0 : ℂ), w₀), l s₀) := by rw [hκf]; simp only [hP₀]
  have hκL : κf s₀ ∈ La := by rw [hκf0]; exact ⟨hκ, hl₀⟩
  have hκs : IsScSmooth (F := ScBanach.const ((ℂ × W) × Q)) Us κf := hPs.scPair hUsd hls
  obtain ⟨m, hm, Hm, hHm1, hmar'⟩ := p1he_margin hA δ h0 hmono hD (cf := cf) (κ := κf s₀)
    (g := gf (κf s₀)) (V := fun y => p1NPre p1NLoc (ηA (x s₀)) (Sum.inl y))
    (p1he_continuous_slice (hgf _ hκL)) (by rw [hκf0]; exact p1tt_cf_zero_at rfl)
    ((hcA _).comp continuous_inl) (by
      obtain ⟨ζ, hN, -⟩ := hadm₁ s₀ hs₀
      have h := (p1ng_pre_inl p1NLoc_affine hN (pt_ne_neg 2)
        (by rw [p1ng_phi_pt2, norm_zero]; exact one_pos)).1
      intro e
      exact p1ng_symm_ne _ (((φp).left_inv h).trans e))
    (fun y => by
      have h : gf (κf s₀) y (p1NPre p1NLoc (ηA (x s₀)) (Sum.inl (p1Mob (cf (κf s₀)) y))) =
          p1NLoc.ex ⟨y, ηB x₀' (Sum.inl y)⟩ := by
        rw [hκf0]; exact (hrel y).symm
      rw [h]
      exact p1NLocEx_mem_img _ _)
  set Hh : ℝ := max (max H₁ H₂) (max (4 / 5) Hm) with hHh
  have hHh1 : Hh < 1 := max_lt (max_lt hH₁1 hH₂1) (max_lt (by norm_num) hHm1)
  have hHh4 : 4 / 5 ≤ Hh := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨b₂, hb₂⟩ := p1ng1_exists_ht_gt hHh1
  -- the extension of the reading on the second sphere
  obtain ⟨O, Ge, hOo, hO₀, hGe, hOG⟩ := p1he_exists_ext hLao hgh hκL
    (θ := fun y => φp (p1NPre p1NLoc (ηA (x s₀)) (Sum.inr (p1Mob (cg (κf s₀)) y))))
    ((p1he_continuous_ghost hA δ h0 hmono hD (x s₀)).comp (p1nf4Mu cg (κf s₀)).continuous)
    (fun y => by
      rw [(φp).left_inv (p1ng1_inr_source _ _)]
      have h : gh (κf s₀) y (p1NPre p1NLoc (ηA (x s₀)) (Sum.inr (p1Mob (cg (κf s₀)) y))) =
          p1NPre p1NLoc (ηB x₀') (Sum.inr y) := by
        rw [hκf0]; exact (hrelg y).symm
      rw [h]
      exact p1ng1_inr_source _ _)
  obtain ⟨N₃, hN₃, hN₃o, h0N₃⟩ := _root_.eventually_nhds_iff.1
    (p1he_near_O hA δ h0 hmono hD (fun j => (hs1 j).ge) hcg' hκL hOo hO₀)
  -- the far part
  have hxc : ContinuousOn x Us := hxs.isSc1.isSc0.continuousOn_base
  have hac : ContinuousOn a Us := has.isSc1.isSc0.continuousOn_base
  have hPc : ContinuousOn P Us := hPs.isSc1.isSc0.continuousOn_base
  have hlc : ContinuousOn l Us := hls.isSc1.isSc0.continuousOn_base
  have hκc : ContinuousOn κf Us := hPc.prodMk hlc
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨GB⟩ := exists_glueData (E := E3) sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨V₁, hV₁o, hs₀V, hV₁U, T, hTs, hT⟩ := p1he_far (cf := cf) (cg := cg) (gf := gf)
    (Gf := Ge) hA δ h0 hmono hD hGA hs1 hB hsB hDB As δ h0 hmono
    hLao hLao hcf' hcg' hHh1 hHh4 GB hgf (fun κ _ y v => hGe (κ, y, v)) hm hUs hκc hκs hxc hxs hs₀
    hκL hκL (hmar' Hh ((le_max_right _ _).trans (le_max_right _ _)) hHh1 _ (fun _ _ => rfl) rfl)
    (H' := H')
    (p1ng1Phi Ha) (p1ng1Phi_near hHa1)
    (fun y hy => p1ng1Phi_eq_one hHa1 (hy.le.trans (le_max_left _ _)))
    (fun y hy => p1ng1Phi_supp hHa1 hy)
    (fun y hy => by
      rw [hκf0]
      exact lt_of_lt_of_le (hH₁ y hy) ((le_max_left _ _).trans (le_max_left _ _)))
    (fun y hy => by
      rw [hκf0]
      exact lt_of_lt_of_le (hH₂ y hy) ((le_max_right _ _).trans (le_max_left _ _)))
    (fun s _ => hcA _)
    (fun s hs => by rw [p1heT, p1nf4Mu_apply]; exact hpt s hs)
  -- a neighbourhood where the readings lie in `O`
  set V₂ : Set (S 0) := V₁ ∩ (Us ∩ (fun s => (κf s, x s)) ⁻¹' N₃) with hV₂
  have hV₂o : IsOpen V₂ := hV₁o.inter ((hκc.prodMk hxc).isOpen_inter_preimage hUs hN₃o)
  have hs₀2 : s₀ ∈ V₂ := ⟨hs₀V, hs₀, h0N₃⟩
  have hV₂d : IsScDomain S V₂ := p1nsi_isScDomain hV₂o
  have hlow : ∀ s ∈ V₂, ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      p1NPre p1NLoc (ηB (T s)) (Sum.inl y) = Gm (l s) y (p1NPre p1NLoc (ηA (x s))
        (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) y))) ∧
      p1NPre p1NLoc (ηB (T s)) (Sum.inr y) = Gg (l s) y (p1NPre p1NLoc (ηA (x s))
        (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P s)) y))) ∧
      p1nsHt (p1Mob (p1ttCf k1 k2 dp (P s)) y) < p1nsHt (p1ng1Pt b₂ 0) ∧
      p1nsHt (p1Mob (p1ttCg k1 k2 dm (P s)) y) < p1nsHt (p1ng1Pt b₂ 0) := by
    intro s hs y hy
    have hya : p1nsHt y ≤ Ha := hy.le.trans (le_max_right _ _)
    obtain ⟨-, hb1, hb2⟩ := hT s hs.1
    obtain ⟨c1, c2, c3⟩ := hb1 y (by rw [hH']; linarith)
    have hχ := p1ng1Phi_eq_one hHa1 hya
    obtain ⟨-, o2, o3⟩ := hOG _ (hN₃ _ hs.2.2 y)
    rw [(φp).left_inv (p1ng1_inr_source _ _)] at o2 o3
    exact ⟨p1he_sec_main hA δ h0 hmono hD hb2 hχ c3,
      p1he_sec_ghost hA δ h0 hmono hD (Gg := gh) hb2 hχ o2 o3, c1.trans hb₂, c2.trans hb₂⟩
  have hbl : ∀ s' ∈ Ioo σ (σ + 1), ∀ t, p1nsHt (p1ng1Pt s' t) < p1nsHt (p1ng1Pt (σ + 1) 0) :=
    fun s' hs' t => (p1ng1_ht_pt_lt _ _).2 hs'.2
  have hlΛ : ∀ s ∈ V₂, l s ∈ Λ := fun s hs => (hT s hs.1).1.1.2
  have hlow0 := hlow s₀ hs₀2
  rw [hP₀] at hlow0
  obtain ⟨V, hVo, hsV, hVs, X, hXs, hX0, hNF, hX⟩ := hneck hV₂o hs₀2 (hTs.of_subset hV₂d
    fun s hs => hs.1) (fun s hs s' hs' t =>
      ⟨(hlow s hs _ (hbl s' hs' t)).1.trans (hgσ _ (hlΛ s hs) s' hs'.1 t _).1,
      (hlow s hs _ (hbl s' hs' t)).2.1.trans (hgσ _ (hlΛ s hs) s' hs'.1 t _).2⟩)
    (fun y hy => ⟨p1ng1_ex_inj _ ((hlow0 y hy).1.trans (hrel y).symm),
      p1ng1_ex_inj _ ((hlow0 y hy).2.1.trans (hrelg y).symm)⟩)
    (fun s' hs' t => ⟨(hrel _).trans (hgσ _ hl₀ s' hs' t _).1,
      (hrelg _).trans (hgσ _ hl₀ s' hs' t _).2⟩)
  -- the last neighbourhood
  set R₁ : ℝ := glSmall (2 * b₂ + 2) with hR₁
  set R₂ : ℝ := min (1 / 2) (glSmall (2 * σ + 5)) with hR₂
  have hR₂0 : 0 < R₂ := lt_min (by norm_num) (glSmall_pos _)
  set V' : Set (S 0) := (Us ∩ (fun s => ‖a s‖) ⁻¹' Iio R₁ ∩
    (Us ∩ (fun s => ‖(P s).1‖) ⁻¹' Iio R₂)) ∩ V with hV'
  have hV'o : IsOpen V' := ((hac.norm.isOpen_inter_preimage hUs isOpen_Iio).inter
    ((continuous_fst.comp_continuousOn hPc).norm.isOpen_inter_preimage hUs isOpen_Iio)).inter hVo
  have ha₀ : a s₀ = 0 := (hPz s₀ hs₀).2 (by rw [hP₀])
  have hs₀' : s₀ ∈ V' := by
    refine ⟨⟨⟨hs₀, ?_⟩, hs₀, ?_⟩, hsV⟩
    · change ‖a s₀‖ < R₁; rw [ha₀, norm_zero]; exact glSmall_pos _
    · change ‖(P s₀).1‖ < R₂; rw [hP₀, norm_zero]; exact hR₂0
  have hsub : V' ⊆ V := fun s hs => hs.2
  obtain ⟨ε, h₁, Hy, hdom⟩ := hNF
  refine ⟨V', hV'o, hs₀', fun s hs => hs.1.1.1, X, hXs.of_subset (p1nsi_isScDomain hV'o) hsub,
    hX0, ⟨ε, h₁, Hy, fun s hs => hdom s (hsub hs)⟩, fun s hs => ?_⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hX s hs.2
  have hs2 : s ∈ V₂ := (hVs hs.2).2
  have hlL : l s ∈ Λ := hlΛ s hs2
  have hL := hlow s hs2
  have hLm : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      p1NPre p1NLoc (ηB (X s)) (Sum.inl y) = p1NPre p1NLoc (ηB (T s)) (Sum.inl y) ∧
      p1NPre p1NLoc (ηB (X s)) (Sum.inr y) = p1NPre p1NLoc (ηB (T s)) (Sum.inr y) := fun y hy =>
    ⟨congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) (n5 y hy).1,
      congrArg (fun v : E2 => p1NLoc.ex ⟨pt 2, v⟩) (n5 y hy).2⟩
  have hDc : Continuous (p1Mob (p1ttCf k1 k2 dp (P s))) :=
    (p1nf4Mu (p1ttCf k1 k2 dp) (P s)).continuous
  have hCc : Continuous (p1Mob (p1ttCg k1 k2 dm (P s))) :=
    (p1nf4Mu (p1ttCg k1 k2 dm) (P s)).continuous
  refine ⟨⟨n1, hlL⟩, n2, n3, n4, fun has0 => ?_, fun has0 => ?_⟩
  · -- `a = 0`
    have key : ∀ y, y ≠ pt 2 → p1NPre p1NLoc (ηB (X s)) (Sum.inl y) = Gm (l s) y
          (p1NPre p1NLoc (ηA (x s)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) y))) ∧
        p1NPre p1NLoc (ηB (X s)) (Sum.inr y) = Gg (l s) y
          (p1NPre p1NLoc (ηA (x s)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P s)) y))) := by
      intro y hy2
      by_cases hy : p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0)
      · exact ⟨(hLm y hy).1.trans (hL y hy).1, (hLm y hy).2.trans (hL y hy).2.1⟩
      · obtain ⟨s', t, hs', rfl⟩ := (p1tc1_pt_of_ht hy).resolve_left hy2
        have hs'' : σ < s' := by linarith
        exact ⟨(n6 has0 s' hs'' t).1.trans (hgσ _ hlL s' hs'' t _).1.symm,
          (n6 has0 s' hs'' t).2.trans (hgσ _ hlL s' hs'' t _).2.symm⟩
    have hdense : Dense ({pt 2}ᶜ : Set S2) := by
      have : Nontrivial S2 := ⟨⟨pt 0, pt 2, by simpa using pt_injective.ne (by decide)⟩⟩
      exact dense_compl_singleton _
    intro y
    exact ⟨congrFun (Continuous.ext_on hdense ((hcB (X s)).comp continuous_inl)
        ((p1he_continuous_slice (HG.main_smooth _ hlL)).comp (continuous_id.prodMk
          ((hcA (x s)).comp (continuous_inl.comp hDc)))) fun z hz => (key z hz).1) y,
      congrFun (Continuous.ext_on hdense ((hcB (X s)).comp continuous_inr)
        ((p1he_continuous_slice (HG.ghost_smooth _ hlL)).comp (continuous_id.prodMk
          ((hcA (x s)).comp (continuous_inr.comp hCc)))) fun z hz => (key z hz).2) y⟩
  · -- `a ≠ 0`
    have hsU := hV₁U hs2.1
    have ha' : (P s).1 ≠ 0 := fun e => has0 ((hPz s hsU).2 e)
    have hb0 : bf (P s) ≠ 0 := by rw [hPb s hsU]; exact has0
    have hconj : ∀ y, p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Inv (nodeSa_c (P s).1) y) =
        p1ng1Inv (nodeSa_c (a s)) (p1Mob (p1ttCg k1 k2 dm (P s)) y) := fun y => by
      have := p1tt_conj n3 ha' hb0 (Hy.cb _ (hdom s hs.2)) y
      rwa [hPb s hsU] at this
    have ha2 : ‖a s‖ < glSmall (2 * b₂ + 2) := hs.1.1.2
    have hP2 : ‖(P s).1‖ < R₂ := hs.1.2.2
    have hR1 := lt_glLength has0 ha2
    have hR2 := lt_glLength ha' (hP2.trans_le (min_le_right _ _))
    have hP12 : ‖(P s).1‖ < 1 / 2 := hP2.trans_le (min_le_left _ _)
    have ha12 : ‖a s‖ < 1 / 2 := ha2.trans_le (min_le_left _ _)
    obtain ⟨ζ, hN, -⟩ := hadm₁ s hsU
    obtain ⟨ζ', hN'⟩ := hadm₂ _ n1
    -- the points near the first sphere
    have hlo : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
        p1NGl β (P s).1 (p1NPre p1NLoc (ηB (X s))) y = Gm (l s) y
          (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s))) (p1Mob (p1ttCf k1 k2 dp (P s)) y)) := by
      intro y hy
      rw [p1ng1_gl_low hβ _ (b := σ + 1) (by linarith) hy,
        p1ng1_gl_low hβ _ (b := b₂) (by linarith) (hL y hy).2.2.1]
      exact (hLm y hy).1.trans (hL y hy).1
    -- the points near the second sphere
    have hgh' : ∀ z, p1nsHt z < p1nsHt (p1ng1Pt (σ + 1) 0) →
        p1NGl β (P s).1 (p1NPre p1NLoc (ηB (X s))) (p1ng1Inv (nodeSa_c (P s).1) z) = Gg (l s) z
          (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s)))
            (p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Inv (nodeSa_c (P s).1) z))) := fun z hz => by
      rw [hconj, p1ng1_gl_ghost hβ p1NLoc_affine hN' ha' hP12 (b := σ + 1) (by linarith) hz,
        p1ng1_gl_ghost hβ p1NLoc_affine hN has0 ha12 (b := b₂) (by linarith) (hL z hz).2.2.2]
      exact (hLm z hz).2.trans (hL z hz).2.1
    refine ⟨fun y hy => ?_, fun y hy => ?_, hconj⟩
    · by_cases hyl : p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0)
      · exact hlo y hyl
      have hb := hy.resolve_left fun e => hyl (e ▸ p1ng1_ht_neg_lt _)
      rcases p1tc1_pt_of_ht hyl with rfl | ⟨s', t, hs', rfl⟩
      · rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, nodeSec_b, if_pos rfl] at hb
        exact absurd hb zero_ne_one
      · have h1 := p1he_b_one hβ hb
        exact (n7 has0 s' ⟨by linarith, by linarith⟩ t).trans
          (hgσ _ hlL s' (by linarith) t _).1.symm
    · obtain ⟨hy1, hy2⟩ := not_or.1 hy
      by_cases hyp : y = pt 2
      · subst hyp
        have := hgh' (-pt 2) (p1ng1_ht_neg_lt _)
        rw [p1ng1_inv_neg] at this
        rw [p1he_inv_pt2]
        exact this
      · obtain ⟨s', t, rfl⟩ := p1cc_exists_pt hyp hy1
        have h1 := p1he_b_ne hβ hy2
        have e : p1ng1Pt s' t = p1ng1Inv (nodeSa_c (P s).1)
            (p1ng1Pt (glLength (P s).1 - s') (glTwist (P s).1 - t)) := by
          rw [p1mx_inv_pt, sub_sub_cancel, sub_sub_cancel]
        rw [p1mx_inv_pt]
        by_cases h5 : s' < glLength (P s).1 - σ
        · exact (n7 has0 s' ⟨by linarith, h5⟩ t).trans
            (hgσ _ hlL (glLength (P s).1 - s') (by linarith) _ _).2.symm
        · have := hgh' (p1ng1Pt (glLength (P s).1 - s') (glTwist (P s).1 - t))
            ((p1ng1_ht_pt_lt _ _).2 (by linarith [not_lt.1 h5]))
          rwa [← e] at this

/-! ## The case `λ = P` as one statement -/

variable (W) in
/-- **The lift near one neck with a target map depending on the parameter and on the point**: the
statement of `GWMemoir.p1tc1_lift_core` with `g` replaced by `Gm κ y` on the first and `Gg κ y` on
the second sphere, both equal to `g` near the node. -/
def P1heLiftCore (β : ℝ → ℝ) : Prop :=
  ∀ (g : S2 → S2) (Gm Gg : ℂ × W → S2 → S2 → S2) (Λ : Set (ℂ × W)),
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g → IsOpen Λ →
    (∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, ℂ × W).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : (ℂ × W) × S2 × S2 => Gm q.1 q.2.1 q.2.2) (κ, y, w)) →
    (∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, ℂ × W).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : (ℂ × W) × S2 × S2 => Gg q.1 q.2.1 q.2.2) (κ, y, w)) →
    (∀ᶠ y in 𝓝 (pt 2 : S2), ∀ κ ∈ Λ, ∀ w, Gm κ y w = g w ∧ Gg κ y w = g w) →
    ∀ (w₀ : W) (bf k1 k2 dp dm : ℂ × W → ℂ) (M : ℝ) (Vw : Set W),
    P1tc1Coef w₀ bf k1 k2 dp dm M Vw → ((0 : ℂ), w₀) ∈ Λ →
    ∀ (S : ScBanach) (Us : Set (S 0)), IsOpen Us →
    ∀ (a : S 0 → ℂ) (x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0)
      (P : S 0 → ℂ × W), IsScSmooth (F := ScBanach.const ℂ) Us a → IsScSmooth Us x →
      IsScSmooth (F := ScBanach.const (ℂ × W)) Us P →
      (∀ s ∈ Us, bf (P s) = a s) → (∀ s ∈ Us, a s = 0 ↔ (P s).1 = 0) →
    ∀ s₀ ∈ Us, P s₀ = ((0 : ℂ), w₀) →
      (∀ s ∈ Us, Gm (P s) (pt 1) (p1NPre p1NLoc (ηA (x s))
        (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) (pt 1)))) = pt 1) →
      (∀ s ∈ Us, ∃ ζ : twoSpheres.S → E2,
        P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4) →
    ∀ N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0), IsOpen N₂ →
      (∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ) →
    ∀ x₀' ∈ N₂,
      (∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inl y) = Gm ((0 : ℂ), w₀) y (p1NPre p1NLoc (ηA (x s₀))
        (Sum.inl (p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀)) y)))) →
      (∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inr y) = Gg ((0 : ℂ), w₀) y (p1NPre p1NLoc (ηA (x s₀))
        (Sum.inr (p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)) y)))) →
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ Us ∧
      ∃ X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0,
      IsScSmooth V X ∧ X s₀ = x₀' ∧ ∀ s ∈ V, X s ∈ N₂ ∧
        (a s = 0 → ∀ y, p1NPre p1NLoc (ηB (X s)) (Sum.inl y) = Gm (P s) y
            (p1NPre p1NLoc (ηA (x s)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) y))) ∧
          p1NPre p1NLoc (ηB (X s)) (Sum.inr y) = Gg (P s) y (p1NPre p1NLoc (ηA (x s))
            (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P s)) y)))) ∧
        (a s ≠ 0 → ∀ y, nodeSec_b β (glLength (P s).1) (nodeU_chart y) = 1 →
          p1NGl β (P s).1 (p1NPre p1NLoc (ηB (X s))) y = Gm (P s) y
            (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s))) (p1Mob (p1ttCf k1 k2 dp (P s)) y)))

include hGA hGC hσD hδ0 hδ hW hs1 hsB hβ in
/-- **The lift for `λ = P`.** -/
theorem p1he_liftCore : P1heLiftCore hA hD hB hDB W β := by
  intro g Gm Gg Λ hg hΛ hGm hGg hn w₀ bf k1 k2 dp dm M Vw HC hw₀ S Us hUs a x P has hxs hPs hPb hPz
    s₀ hs₀ hP₀ hpt hadm₁ N₂ hN₂ hadm₂ x₀' hx₀' hrel hrelg
  obtain ⟨V, hVo, hsV, hVU, X, hXs, hX0, -, hX⟩ := p1he_lift_core hA hD hGA hs1 hB hDB hGC hσD hsB
    hδ0 hδ hW hβ (Q := ℂ × W) ⟨hg, hΛ, hGm, hGg, hn⟩ HC hUs has hxs hPs (l := P) hPs hPb hPz hs₀
    hP₀ (by rw [hP₀]; exact hw₀) hpt hadm₁ hN₂ hadm₂ hx₀' (by rw [hP₀]; exact hrel)
    (by rw [hP₀]; exact hrelg) one_pos
  refine ⟨V, hVo, hsV, hVU, X, hXs, hX0, fun s hs => ?_⟩
  obtain ⟨n1, -, -, -, n5, n6⟩ := hX s hs
  exact ⟨n1.1, n5, fun e y hy => (n6 e).1 y (Or.inr hy)⟩

end Core

end GWMemoir
