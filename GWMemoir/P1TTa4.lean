import GWMemoir.P1TTa3

/-!
# The lift for general neck data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 and
Lemmas 3.14–3.17 (transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps).

`GWMemoir.P1NN105` for general coefficients.  The data are

* a change of target `g`;
* coefficients `κ₁, κ₂, d₊, d₋` and gluing parameters `a = b(a′, w)`, `a′ = A(a, w)` over a
  finite-dimensional space `W ∋ w` (`P1ttCoef`), and an sc-smooth `w = v(x)`;
* a base point `(0, x₀)` and `x′₀` with `exp(η(x′₀)) = g ∘ exp(η(x₀)) ∘ (D₀ ⊔ C₀)`, where `D_κ`, `C_κ`
  are the domain maps `p1ttCf`, `p1ttCg` of the coefficients.

* `p1ttPar`, `p1tt_neck_lift`: the parameter map and the neck part of the lift with its equations;
* `p1tt_pre_rel_ne`: the relation of the glued maps for `a ≠ 0`;
* **`p1tt_lift_core`**: an sc-smooth `F(a, x) = (a′, π_{a′} T̃(a, x))` near `(0, x₀)` with
  `⊕_{a′} exp(η(F)) = g ∘ ⊕_a exp(η) ∘ D` for `a ≠ 0`, `exp(η(F)) = g ∘ exp(η) ∘ (D ⊔ C)` over
  `a = 0`.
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

/-! ## 1. The coefficients and the parameter map -/

section Coef

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Coefficients near `w₀`** with the inverse gluing parameter: `a = b(a′, w)` for
`a′ = A(a, w)`, `(a, w) ∈ N`. -/
structure P1ttCoef (w₀ : W) (bf k1 k2 dp dm PA : ℂ × W → ℂ) (M : ℝ) (Vw : Set W)
    (N : Set (ℂ × W)) : Prop where
  k1_smooth : ContDiff ℝ ∞ k1
  k2_smooth : ContDiff ℝ ∞ k2
  dp_smooth : ContDiff ℝ ∞ dp
  dm_smooth : ContDiff ℝ ∞ dm
  M_nonneg : 0 ≤ M
  cpt : ∃ Kv : Set W, IsCompact Kv ∧ Vw ⊆ Kv
  mem : w₀ ∈ Vw
  hyp : ∀ h₁, 3 * M + 1 ≤ h₁ → ∃ ε > 0, p1ttHyp ε Vw h₁ bf k1 k2 dp dm M
  N_open : IsOpen N
  N_mem : ((0 : ℂ), w₀) ∈ N
  par_smooth : ContDiffOn ℝ ∞ PA N
  par_b : ∀ q ∈ N, bf (PA q, q.2) = q.1
  par_ne : ∀ q ∈ N, q.1 ≠ 0 → PA q ≠ 0
  par_zero : ∀ q ∈ N, q.1 = 0 → PA q = 0

/-- **The parameter map** `P(a, x) = (A(a, v x), v x)`. -/
def p1ttPar {X : Type} (PA : ℂ × W → ℂ) (v : X → W) (q : ℂ × X) : ℂ × W :=
  (PA (q.1, v q.2), v q.2)

end Coef

/-! ## 2. The neck part with its equations -/

section Lift

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β β' : ℝ → ℝ} (hβ : IsCutoff β)
  (hβ' : IsCutoff β') (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) {κ D : ℝ} (hW : P1ndtWt δ κ D) (b : (p1ndtD2 δ h0 hmono) 0)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The neck part of the lift, sc-smooth across `a = 0`, with its equations.** -/
theorem p1tt_neck_lift (hδ : 0 < δ 0) (hb : b ∈ (p1ndtD2 δ h0 hmono).smooth) {w₀ : W}
    {bf k1 k2 dp dm PA : ℂ × W → ℂ} {M : ℝ} {Vw : Set W} {N : Set (ℂ × W)}
    (HC : P1ttCoef w₀ bf k1 k2 dp dm PA M Vw N) {Ux : Set (EU 0)} (hUx : IsOpen Ux) {v : EU 0 → W}
    (hvc : ContinuousOn v Ux) (hvs : IsScSmooth (F := ScBanach.const W) Ux v) :
    ∃ h₀, 1 ≤ h₀ ∧ ∀ h₁, h₀ ≤ h₁ →
      ∀ L₀ : Set (ℂ × W), IsOpen L₀ → ((0 : ℂ), w₀) ∈ L₀ → ∃ ε > 0,
      ∃ H : p1ttHyp ε Vw h₁ bf k1 k2 dp dm M,
        ∃ U : Set (((ScBanach.const ℂ).prod EU) 0), IsOpen U ∧ U ⊆ p1nexDomE hA δ h0 hmono hD ∧
          (∀ x ∈ Ux, v x = w₀ → ((0 : ℂ), x) ∈ U) ∧
          (∀ p ∈ U, p.2 ∈ Ux ∧ (p.1, v p.2) ∈ N ∧ p1ttPar PA v p ∈ tr257_dom ε Vw ∧
            p1ttPar PA v p ∈ L₀) ∧
          ContinuousOn (p1ttPar PA v) U ∧
          IsScSmooth (F := ScBanach.const (ℂ × W)) U (p1ttPar PA v) ∧
          (∀ k : Fin 2, IsScSmooth U
            (p1nexNkE hA hG hβ δ h0 hmono hD hW b
              (h257_Φ δ h0 hmono hβ hβ' (p1ttData H)) (p1ttPar PA v) k)) ∧
          ∀ p ∈ U, ∀ k : Fin 2,
            tr257_Solves δ h0 hmono hβ hβ' (h257_α h₁ (p1ttPar PA v p).1)
              (bf (p1ttPar PA v p))
              (tr257_cylMap fun z => p1ncLfNp k1 k2 dp (p1ttPar PA v p) (z + h₁))
              (tr257_cylMap fun z => p1ncLfNm k1 k2 dm (p1ttPar PA v p) (z - h₁))
              (p1nexQk δ h0 hmono k 0
                (p1ndtXi hG hβ δ h0 hmono hW
                  (bf (p1ttPar PA v p), p1nexNB δ h0 hmono 0 p.2.1 + b)))
              (p1nexNkE hA hG hβ δ h0 hmono hD hW b
                (h257_Φ δ h0 hmono hβ hβ' (p1ttData H)) (p1ttPar PA v) k p) := by
  obtain ⟨Kv, hKv, hVK⟩ := HC.cpt
  obtain ⟨h₀, hh₀, hall⟩ := p1tt_theorem_2_57_sol δ h0 hmono hβ hβ' hδ hKv hVK HC.M_nonneg
    HC.k1_smooth HC.k2_smooth HC.hyp
  refine ⟨h₀, hh₀, fun h₁ hh L₀ hL₀o hL₀ => ?_⟩
  obtain ⟨ε, hε, H, O, hO, hOd, hV0, hΦ, hsol⟩ := hall h₁ hh
  set U₁ : Set (((ScBanach.const ℂ).prod EU) 0) := {p | p.1 ∈ p1ndtBall ∧ p.2 ∈ Ux} with hU₁
  have hU₁o : IsOpen U₁ :=
    (p1ndt_isOpen_ball.preimage continuous_fst).inter (hUx.preimage continuous_snd)
  have hcv₁ : ContinuousOn (fun p : ((ScBanach.const ℂ).prod EU) 0 => (p.1, v p.2)) U₁ :=
    continuousOn_fst.prodMk (hvc.comp continuousOn_snd fun p hp => hp.2)
  set U₀ : Set (((ScBanach.const ℂ).prod EU) 0) :=
    U₁ ∩ (fun p : ((ScBanach.const ℂ).prod EU) 0 => (p.1, v p.2)) ⁻¹' N with hU₀
  have hU₀o : IsOpen U₀ := hcv₁.isOpen_inter_preimage hU₁o HC.N_open
  have hU₀d : IsScDomain _ U₀ := p1nsi_isScDomain hU₀o
  set PF : ℂ × W → ℂ × W := fun q => (PA q, q.2) with hPF
  have hPFs : ContDiffOn ℝ ∞ PF N := HC.par_smooth.prodMk contDiffOn_snd
  have hfst : IsScSmooth (F := ScBanach.const ℂ) U₀
      (fun p : ((ScBanach.const ℂ).prod EU) 0 => p.1) :=
    (ScBanach.prodFstOp (ScBanach.const ℂ) EU).isScSmooth hU₀d
  have hsnd : IsScSmooth U₀ (fun p : ((ScBanach.const ℂ).prod EU) 0 => p.2) :=
    (ScBanach.prodSndOp (ScBanach.const ℂ) EU).isScSmooth hU₀d
  have hv' : IsScSmooth (F := ScBanach.const W) U₀
      (fun p : ((ScBanach.const ℂ).prod EU) 0 => v p.2) :=
    hvs.comp hU₀d (p1nsi_isScDomain hUx) hsnd fun p hp => hp.1.2
  have hpair : IsScSmooth (F := (ScBanach.const ℂ).prod (ScBanach.const W)) U₀
      (fun p : ((ScBanach.const ℂ).prod EU) 0 => (p.1, v p.2)) := hfst.scPair hU₀d hv'
  have hNd : IsScDomain ((ScBanach.const ℂ).prod (ScBanach.const W)) N :=
    p1nsi_isScDomain HC.N_open
  have hF : IsScSmooth (E := (ScBanach.const ℂ).prod (ScBanach.const W))
      (F := ScBanach.const (ℂ × W)) N PF :=
    IsScSmooth.of_contDiffOn_finiteDimensional hNd hPFs
  have hPs : IsScSmooth (F := ScBanach.const (ℂ × W)) U₀ (p1ttPar PA v) :=
    hF.comp hU₀d hNd hpair fun p hp => hp.2
  have hPc : ContinuousOn (p1ttPar PA v) U₀ :=
    hPFs.continuousOn.comp (hcv₁.mono inter_subset_left) fun p hp => hp.2
  set U : Set (((ScBanach.const ℂ).prod EU) 0) := U₀ ∩ p1ttPar PA v ⁻¹' (O ∩ L₀) with hUdef
  have hUo : IsOpen U := hPc.isOpen_inter_preimage hU₀o (hO.inter hL₀o)
  have hUd : IsScDomain _ U := p1nsi_isScDomain hUo
  have hUs : U ⊆ p1nexDomE hA δ h0 hmono hD := fun p hp => hp.1.1.1
  have hPU : IsScSmooth (F := ScBanach.const (ℂ × W)) U (p1ttPar PA v) :=
    hPs.of_subset hUd fun p hp => hp.1
  refine ⟨ε, hε, H, U, hUo, hUs, fun x hx hxv => ?_, fun p hp => ⟨hp.1.1.2, hp.1.2, hOd hp.2.1,
    hp.2.2⟩, hPc.mono fun p hp => hp.1, hPU, fun k => p1nex_isScSmooth_NkE hA hG hβ δ h0 hmono hD
      hW b hb hUd hUs hO hΦ hPU (fun p hp => hp.2.1) k, fun p hp k => ?_⟩
  · have hN : ((0 : ℂ), v x) ∈ N := by rw [hxv]; exact HC.N_mem
    refine ⟨⟨⟨?_, hx⟩, hN⟩, ?_⟩
    · change ‖ContinuousLinearMap.id ℝ ℂ 0‖ < 1 / 2
      norm_num
    · have e : p1ttPar PA v (((0 : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0) = ((0 : ℂ), w₀) :=
        Prod.ext (HC.par_zero _ hN rfl) hxv
      change p1ttPar PA v (((0 : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0) ∈ O ∩ L₀
      rw [e]
      exact ⟨hV0 _ HC.mem, hL₀⟩
  · have hs := hsol (p1ttPar PA v p, p1nexQk δ h0 hmono k 0
      (p1nexXiB (A := A) hG hβ δ h0 hmono hW b (p1nexIota hA δ h0 hmono hD 0 p))) hp.2.1
    have e : bf (p1ttPar PA v p) = p.1 := HC.par_b _ hp.1.2
    have hs' := hs
    simp only [e] at hs' ⊢
    exact hs'

end Lift

/-! ## 3. The relation for `a ≠ 0` -/

section Rel

variable {g : S2 → S2} {Ge : E2 → E2} (hG : ContDiff ℝ ∞ (p1nexG Ge)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {κ Dw : ℝ} (hW : P1ndtWt δ κ Dw)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA δ h0 hmono) (hGC : GlueCharts A) (hσD : P1NSigDisc A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}
variable {d d' : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)
local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The relation of the glued maps for the section with replaced necks**, `a, a′ ≠ 0`:
`GWMemoir.p1ng1_pre_rel_ne` for general coefficients. -/
theorem p1tt_pre_rel_ne (Hy : p1ttHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) (ha2 : ‖p.1‖ < 1 / 2)
    (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1)
    (hgc : Continuous g) {O : Set E2} (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
    (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source)
    {b₀ : (p1ndtD2 δ h0 hmono) 0}
    (hB : ∀ (R ϑ : ℝ) (j : Fin 2), ∀ᵐ y ∂cyl,
      p1ndtGl β δ h0 hmono R ϑ b₀ j y = p1nf2BgGl β R (p1nexCast j) y)
    (hb₀ : ∀ j : Fin 2, (p1nexQk δ h0 hmono j 0 b₀).1 = 0 ∧
      (p1nexQk δ h0 hmono j 0 b₀).2.2 = 0 ∧ ∃ wb : H (3 + 0) (hdm 0),
        qP δ h0 hmono 0 wb = (p1nexQk δ h0 hmono j 0 b₀).2.1 ∧
          ∀ᵐ y ∂cyl, 1 < y.1 → (vl wb) y = p1nf2Bg (p1nexCast j) y)
    {x T : EU 0} {n : Fin p1mcN → (scPair δ h0 hmono) 0} {fm : ℝ × ℝ → ℝ × ℝ}
    (hS : ∀ k : Fin 2, tr257_Solves δ h0 hmono hβ hβ (h257_α h p.1) (b p)
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h)) fm
      (p1nexQk δ h0 hmono k 0
        (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x.1 + b₀))) (n (p1nexCast k)))
    {S σ : ℝ} (hS1 : 1 ≤ S) (hσs : saSig hGC ≤ σ) (hσh : h + S ≤ σ)
    {ζ ζ' : twoSpheres.S → E2} (hN : P1NGluNeck 1 d (ηe x) ζ)
    (hOn : ∀ s, S ≤ s → s ≤ glLength (b p) - S → ∀ t,
      φp (p1NGl β (b p) (p1NPre p1NLoc (ηe x)) (p1ng1Pt s t)) ∈ O)
    (hN' : P1NGluNeck 1 d' (ηe (p1ng1Pre hA δ h0 hmono hD hGC hσD hσs Hy.h_pos.le
      (p1ng1Bg δ h0 hmono b₀) T n)) ζ')
    {D C : S2 → S2} (hDc : Continuous D)
    (hDN : ∀ s ∈ Ioo 0 (glLength (h257_α h p.1)), ∀ t,
      D (p1ng1Pt (s + h) t) = p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2)
    (hDC : ∀ z, D (p1ng1Inv (nodeSa_c p.1) z) = p1ng1Inv (nodeSa_c (b p)) (C z))
    {b₂ : ℝ} (hb₂ : b₂ + 1 ≤ glLength (b p) / 2) (hσR : σ + 1 + 1 ≤ glLength p.1 / 2)
    (h1 : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (D y) < p1nsHt (p1ng1Pt b₂ 0))
    (h2 : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (C y) < p1nsHt (p1ng1Pt b₂ 0))
    (hT : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      p1NPre p1NLoc (ηe T) (Sum.inl y) = g (p1NPre p1NLoc (ηe x) (Sum.inl (D y))))
    (hTg : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      p1NPre p1NLoc (ηe T) (Sum.inr y) = g (p1NPre p1NLoc (ηe x) (Sum.inr (C y))))
    (hGl : Continuous (p1NGl β (b p) (p1NPre p1NLoc (ηe x))))
    (hGl' : Continuous (p1NGl β p.1 (p1NPre p1NLoc (ηe (p1ng1Pre hA δ h0 hmono hD hGC hσD hσs
      Hy.h_pos.le (p1ng1Bg δ h0 hmono b₀) T n))))) (y : S2) :
    p1NGl β p.1 (p1NPre p1NLoc (ηe (p1ng1Pre hA δ h0 hmono hD hGC hσD hσs Hy.h_pos.le
        (p1ng1Bg δ h0 hmono b₀) T n))) y =
      g (p1NGl β (b p) (p1NPre p1NLoc (ηe x)) (D y)) := by
  obtain ⟨b', k1', k2', dp', dm', H', e0, e1, e2, e3, -⟩ := Hy.conv hp
  have eN := p1tt_Np_congr e1 e2 e3
  rw [← eN] at hS hDN
  rw [← e0] at hS hOn hDC hb₂ hGl ⊢
  exact p1ng1_pre_rel_ne hG hβ hW hA hD hGC hσD H' hp ha ha2 hs0X hs0Y hgc hO hOs hB hb₀ hS hS1
    hσs hσh hN hOn hN' hDc hDN hDC hb₂ hσR h1 h2 hT hTg hGl hGl' y

end Rel

/-- **Over `a′ = 0` the ghost-sphere map in cylinder coordinates.** -/
lemma p1tt_cg_zero_pt {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {k1 k2 dm : ℂ × W → ℂ} {κ : ℂ × W} (ha : κ.1 = 0) (hk : k1 κ = 0) (s t : ℝ) :
    p1Mob (p1ttCg k1 k2 dm κ) (p1ng1Pt s t) = p1ng1Pt (s - (dm κ).re) (t - (dm κ).im) := by
  rw [p1ng1Pt, p1ng1Pt, p1tt_cg_zero ha hk, p1nez_ep_eq, p1nez_ep_eq, p1ncLfEp, p1ncLfEp,
    ← Complex.exp_add]
  congr 2
  have h1 := Complex.re_add_im (dm κ)
  push_cast
  linear_combination (-2 * Real.pi : ℂ) * h1

/-! ## 4. The lift -/

section Core

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGC : GlueCharts A) (hσD : P1NSigDisc A) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) (hs1 : ∀ j, A.s0 j = 1)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

set_option maxHeartbeats 2000000 in
include hδ0 hδ hW hs1 in
/-- **The lift near `(0, x₀)` for general neck data.** -/
theorem p1tt_lift_core {g : S2 → S2} (hgs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g)
    {O : Set E2} {Ge : E2 → E2} (hOo : IsOpen O) (hGes : ContDiff ℝ ∞ Ge)
    (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source)
    (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
    {bf k1 k2 dp dm PA : ℂ × W → ℂ} {M : ℝ} {Vw : Set W} {N : Set (ℂ × W)}
    {Ux : Set (EU 0)} (hUx : IsOpen Ux) {v : EU 0 → W}
    (hvc : ContinuousOn v Ux) (hvs : IsScSmooth (F := ScBanach.const W) Ux v)
    {x₀ x₀' : EU 0} (hx₀ : x₀ ∈ Ux) (HC : P1ttCoef (v x₀) bf k1 k2 dp dm PA M Vw N)
    (hpt : ∀ x ∈ Ux, ∀ κ ∈ p1ttLa k1 k2, κ.2 = v x →
      g (p1NPre p1NLoc (ηe x) (Sum.inl (p1Mob (p1ttCf k1 k2 dp κ) (pt 1)))) = pt 1)
    {N₁ N₂ : Set (EU 0)} (hN₁o : IsOpen N₁) (hN₂o : IsOpen N₂)
    (hadm₁ : ∀ x ∈ N₁, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηe x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηe x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    (hr₀ : x₀ ∈ N₁) (hr₀' : x₀' ∈ N₂)
    (hOg : ∀ y, φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)) ∈ O)
    (hrel : ∀ y, p1NPre p1NLoc (ηe x₀') (Sum.inl y) =
      g (p1NPre p1NLoc (ηe x₀) (Sum.inl (p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), v x₀)) y))))
    (hrelg : ∀ y, p1NPre p1NLoc (ηe x₀') (Sum.inr y) =
      g (p1NPre p1NLoc (ηe x₀) (Sum.inr (p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), v x₀)) y))))
    (hmar : ∃ m : ℝ, 0 < m ∧ ∃ Hm : ℝ, Hm < 1 ∧ ∀ H : ℝ, Hm ≤ H → H < 1 → ∀ y : S2,
      4 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
        ((g (retr (p1ng1Kq hA δ h0 hmono hD (p1ttCf k1 k2 dp) H
          ((((0 : ℂ), v x₀), x₀) : ((ScBanach.const (ℂ × W)).prod EU) 0) y)) : S2) : E3)) :
    ∃ V : Set (((ScBanach.const ℂ).prod EU) 0), IsOpen V ∧ ((0 : ℂ), x₀) ∈ V ∧
      ∃ F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0,
        IsScSmooth V F ∧ F ((0 : ℂ), x₀) = ((0 : ℂ), x₀') ∧
        IsScSmooth (F := ScBanach.const (ℂ × W)) V (p1ttPar PA v) ∧
        (∃ (ε h₁ : ℝ) (_ : p1ttHyp ε Vw h₁ bf k1 k2 dp dm M),
          ∀ q ∈ V, p1ttPar PA v q ∈ tr257_dom ε Vw) ∧
        ∀ q ∈ V, q.2 ∈ Ux ∧ ‖(F q).1‖ < saA1 hGC ∧ (F q).2 ∈ N₂ ∧
          (F q).1 = (p1ttPar PA v q).1 ∧
          (q.1, v q.2) ∈ N ∧ p1ttPar PA v q ∈ p1ttLa k1 k2 ∧
          p1NProj hA δ h0 hmono hD hGC hσD hβ (F q).1 (F q).2 = (F q).2 ∧
          sdnl_cZ q.1 = Complex.exp (2 * Real.pi * (dm (p1ttPar PA v q) - dp (p1ttPar PA v q))) *
            sdnl_cZ (F q).1 ∧
          (q.1 = 0 ↔ (F q).1 = 0) ∧
          (q.1 = 0 → ∀ y,
            p1NPre p1NLoc (ηe (F q).2) (Sum.inl y) =
              g (p1NPre p1NLoc (ηe q.2) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (p1ttPar PA v q)) y))) ∧
            p1NPre p1NLoc (ηe (F q).2) (Sum.inr y) =
              g (p1NPre p1NLoc (ηe q.2) (Sum.inr (p1Mob (p1ttCg k1 k2 dm (p1ttPar PA v q)) y)))) ∧
          (q.1 ≠ 0 → ∀ y, p1NGl β (F q).1 (p1NPre p1NLoc (ηe (F q).2)) y =
            g (p1NGl β q.1 (p1NPre p1NLoc (ηe q.2))
              (p1Mob (p1ttCf k1 k2 dp (p1ttPar PA v q)) y))) := by
  have hGm : ContDiff ℝ ∞ (p1nexG Ge) := contDiff_p1nexG hGes
  have hs0X := hs1 (glNodeX A)
  have hs0Y := hs1 (glNodeY A)
  obtain ⟨b, hb, hB, hb₀⟩ := p1ng1_exists_bg hA δ h0 hmono hs0X hs0Y hδ
  have hb₀' : ∀ j : Fin 2, (p1nexQk δ h0 hmono j 0 b).1 = 0 ∧
      (p1nexQk δ h0 hmono j 0 b).2.2 = 0 ∧ ∃ wb : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0),
        qP δ h0 hmono 0 wb = (p1nexQk δ h0 hmono j 0 b).2.1 ∧
          ∀ᵐ y ∂cyl, 1 < y.1 → (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) wb : ℝ × ℝ → ℝ) y =
            p1nf2Bg (p1nexCast j) y := fun j => (hb₀ j).2
  obtain ⟨h₁, hh₁, hall⟩ := p1tt_neck_lift hA hGm hβ hβ δ h0 hmono hD hW b
    hδ0 hb HC hUx hvc hvs
  have hN00 : ((0 : ℂ), v x₀) ∈ N := HC.N_mem
  have hk10 : k1 ((0 : ℂ), v x₀) = 0 := by
    obtain ⟨ε, -, Hy⟩ := HC.hyp _ le_rfl
    exact Hy.k1_zero _ HC.mem
  have hκ : ((0 : ℂ), v x₀) ∈ p1ttLa k1 k2 := p1ttLa_zero rfl
  -- the readings of the source sections
  obtain ⟨Sn, hSn1, hSn⟩ := p1ng1_exists_nbhd hA δ h0 hmono hD (fun j => (hs1 j).ge) hOo x₀ hOg
  obtain ⟨N₃, hN₃, hN₃o, h0N₃⟩ := eventually_nhds_iff.1 hSn
  -- heights and the cut-off
  set σ : ℝ := max (h₁ + Sn) (saSig hGC) with hσdef
  have hσs : saSig hGC ≤ σ := le_max_right _ _
  have hσh : h₁ + Sn ≤ σ := le_max_left _ _
  set Hs : ℝ := p1nsHt (p1ng1Pt (σ + 1) 0) with hHs
  have hHs1 : Hs < 1 := p1ng1_ht_pt_lt_one _
  set Ha : ℝ := max (19 / 20) Hs with hHa
  have hHa1 : Ha < 1 := max_lt (by norm_num) hHs1
  set H' : ℝ := (1 + Ha) / 2 with hH'
  have hH'1 : H' < 1 := by rw [hH']; linarith
  obtain ⟨hΛo, hcf, hcg⟩ := p1tt_families HC.k1_smooth HC.k2_smooth HC.dp_smooth HC.dm_smooth
  obtain ⟨H₁, hH₁1, hH₁⟩ := p1ng1_exists_height (f := p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), v x₀)))
    (p1nf4Mu (p1ttCf k1 k2 dp) ((0 : ℂ), v x₀)).continuous
    (fun y hy => p1tt_cf_zero_pt2 rfl hy) hH'1
  obtain ⟨H₂, hH₂1, hH₂⟩ := p1ng1_exists_height (f := p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), v x₀)))
    (p1nf4Mu (p1ttCg k1 k2 dm) ((0 : ℂ), v x₀)).continuous
    (fun y hy => p1tt_cg_zero_pt2 rfl hk10 hy) hH'1
  obtain ⟨m, hm, Hm, hHm1, hmar'⟩ := hmar
  set Hh : ℝ := max (max H₁ H₂) (max (4 / 5) Hm) with hHh
  have hHh1 : Hh < 1 := max_lt (max_lt hH₁1 hH₂1) (max_lt (by norm_num) hHm1)
  have hHh4 : 4 / 5 ≤ Hh := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨b₂, hb₂⟩ := p1ng1_exists_ht_gt hHh1
  -- the neighbourhood of the parameters
  set η₁ : ℝ := min (saA1 hGC) (glSmall (2 * σ + 5)) with hη₁
  have hη₁0 : 0 < η₁ := lt_min (saA1_pos hGC) (glSmall_pos _)
  set L₀ : Set (ℂ × W) := p1ttLa k1 k2 ∩ {κ | ‖κ.1‖ < η₁} with hL₀
  have hL₀o : IsOpen L₀ := hΛo.inter (isOpen_lt (by fun_prop) continuous_const)
  have hL₀0 : ((0 : ℂ), v x₀) ∈ L₀ := by
    refine ⟨hκ, ?_⟩
    change ‖(0 : ℂ)‖ < η₁; rw [norm_zero]; exact hη₁0
  obtain ⟨ε, hε, Hy, U, hUo, hUd, hU0, hUp, hPc, hPs, hNs, hSol⟩ :=
    hall h₁ le_rfl L₀ hL₀o hL₀0
  have hs₀U : ((0 : ℂ), x₀) ∈ U := hU0 x₀ hx₀ rfl
  have hpar0 : p1ttPar PA v (((0 : ℂ), x₀) : ((ScBanach.const ℂ).prod EU) 0) =
    ((0 : ℂ), v x₀) := Prod.ext (HC.par_zero _ hN00 rfl) rfl
  have hUdom : IsScDomain ((ScBanach.const ℂ).prod EU) U := p1nsi_isScDomain hUo
  -- the far part
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨GB⟩ := exists_glueData (E := E3) sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨hσc, hσsm⟩ := p1nf4_snd_witness (E := EU) hUo
  obtain ⟨V₁, hV₁o, hs₀V, hV₁U, T, hTs, hT⟩ := p1ng1_far (cf := p1ttCf k1 k2 dp) (cg := p1ttCg k1 k2 dm)
    (gf := g) (Gf := Ge) hA δ h0 hmono hD hGC hs1 As δ h0 hmono
    hΛo hΛo hcf hcg hHh1 hHh4 GB hgs hGes hm hUo hPc hPs hσc hσsm hs₀U
    (by rw [hpar0]; exact hκ) (by rw [hpar0]; exact hκ)
    (by rw [hpar0]; exact hmar' Hh ((le_max_right _ _).trans (le_max_right _ _)) hHh1) (H' := H') (p1ng1Phi Ha) (p1ng1Phi_near hHa1)
    (fun y hy => p1ng1Phi_eq_one hHa1 (hy.le.trans (le_max_left _ _)))
    (fun y hy => p1ng1Phi_supp hHa1 hy)
    (fun y hy => by
      rw [hpar0]; exact lt_of_lt_of_le (hH₁ y hy) ((le_max_left _ _).trans (le_max_left _ _)))
    (fun y hy => by
      rw [hpar0]; exact lt_of_lt_of_le (hH₂ y hy) ((le_max_right _ _).trans (le_max_left _ _)))
    (fun s _ => p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD s.2).1)
    (fun s hs => by
      rw [p1ng1T, p1nf4Mu_apply]
      exact hpt s.2 (hUp s hs).1 _ (hUp s hs).2.2.2.1 rfl)
  -- the section with replaced necks
  set n : Fin p1mcN → ((ScBanach.const ℂ).prod EU) 0 → (scPair δ h0 hmono) 0 := fun k =>
    p1nexNkE hA hGm hβ δ h0 hmono hD hW b (h257_Φ δ h0 hmono hβ hβ (p1ttData Hy))
      (p1ttPar PA v) (p1nexCast.symm k) with hn
  have hh₁0 : 0 ≤ h₁ := Hy.h_pos.le
  set P : ((ScBanach.const ℂ).prod EU) 0 → EU 0 := fun s =>
    p1ng1Pre hA δ h0 hmono hD hGC hσD hσs hh₁0 (p1ng1Bg δ h0 hmono b) (T s) (fun k => n k s)
    with hP
  have hV₁d : IsScDomain ((ScBanach.const ℂ).prod EU) V₁ := p1nsi_isScDomain hV₁o
  have hPsm : IsScSmooth V₁ P :=
    p1ng1_pre_smooth hA δ h0 hmono hD hGC hσD hσs hh₁0 (fun k => (hb₀ _).1) hV₁d hTs
      (fun k => (hNs _).of_subset hV₁d hV₁U)
  have hPc' : ContinuousOn P V₁ := hPsm.isSc1.isSc0.continuousOn_base
  -- facts on `U`
  have hfac : ∀ q ∈ U, q.2 ∈ Ux ∧ p1ttPar PA v q ∈ tr257_dom ε Vw ∧
      p1ttPar PA v q ∈ p1ttLa k1 k2 ∧ (q.1, v q.2) ∈ N ∧ ‖(p1ttPar PA v q).1‖ < η₁ ∧
      bf (p1ttPar PA v q) = q.1 ∧ (q.1 ≠ 0 → (p1ttPar PA v q).1 ≠ 0) ∧
      (q.1 = 0 → (p1ttPar PA v q).1 = 0) := fun q hq => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hUp q hq
    exact ⟨a1, a3, a4, a2, a5, HC.par_b _ a2, HC.par_ne _ a2, HC.par_zero _ a2⟩
  -- the far part below the height of `y(σ + 1, 0)`
  have hlow : ∀ q ∈ V₁, q.2 ∈ N₃ → ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      p1NPre p1NLoc (ηe (T q)) (Sum.inl y) = g (p1NPre p1NLoc (ηe q.2)
        (Sum.inl (p1Mob (p1ttCf k1 k2 dp (p1ttPar PA v q)) y))) ∧
      p1NPre p1NLoc (ηe (T q)) (Sum.inr y) = g (p1NPre p1NLoc (ηe q.2)
        (Sum.inr (p1Mob (p1ttCg k1 k2 dm (p1ttPar PA v q)) y))) ∧
      p1nsHt (p1Mob (p1ttCf k1 k2 dp (p1ttPar PA v q)) y) < p1nsHt (p1ng1Pt b₂ 0) ∧
      p1nsHt (p1Mob (p1ttCg k1 k2 dm (p1ttPar PA v q)) y) < p1nsHt (p1ng1Pt b₂ 0) := by
    intro q hq hq3 y hy
    have hya : p1nsHt y ≤ Ha := hy.le.trans (le_max_right _ _)
    obtain ⟨-, hb1, hb2⟩ := hT q hq
    obtain ⟨c1, c2, c3⟩ := hb1 y (by rw [hH']; linarith)
    have hχ := p1ng1Phi_eq_one hHa1 hya
    exact ⟨p1ng1_sec_main hA δ h0 hmono hD hb2 hχ c3,
      p1ng1_sec_ghost hA δ h0 hmono hD hO hOs hb2 hχ ((hN₃ _ hq3).1 _), c1.trans hb₂, c2.trans hb₂⟩
  -- the equations of the neck part
  have hSol' : ∀ q ∈ U, ∀ k : Fin 2, tr257_Solves δ h0 hmono hβ hβ
      (h257_α h₁ (p1ttPar PA v q).1) (bf (p1ttPar PA v q))
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp (p1ttPar PA v q) (z + h₁))
      (tr257_cylMap fun z => p1ncLfNm k1 k2 dm (p1ttPar PA v q) (z - h₁))
      (p1nexQk δ h0 hmono k 0 (p1ndtXi hGm hβ δ h0 hmono hW
        (bf (p1ttPar PA v q), p1nexNB δ h0 hmono 0 q.2.1 + b))) (n (p1nexCast k) q) := by
    intro q hq k
    have := hSol q hq k
    rw [hn]
    simp only [Equiv.symm_apply_apply]
    exact this
  -- the value at the base point
  have hbase : P ((0 : ℂ), x₀) = x₀' := by
    obtain ⟨ζ, hN, hζ⟩ := hadm₁ x₀ hr₀
    obtain ⟨ζ', hN', hζ'⟩ := hadm₂ x₀' hr₀'
    obtain ⟨-, f2, f3, f4, f5, f8, f9, f10⟩ := hfac _ hs₀U
    have hS0 := hSol' _ hs₀U
    refine p1tt_pre_zero hA hD hGm hβ hW hGC hσD (p := p1ttPar PA v ((0 : ℂ), x₀)) (x := x₀)
      (x' := x₀') (T := T ((0 : ℂ), x₀)) (n := fun k => n k ((0 : ℂ), x₀)) Hy f2 (f10 rfl)
      hs0X hs0Y hB hb₀' hS0 hO hSn1 (hN₃ _ h0N₃).2.1 (fun s _ t => (hN₃ _ h0N₃).1 _) hσs hσh hN hζ
      hN' hζ' (D := p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), v x₀)))
      (fun s hs t => ?_) (fun y hy => ?_) hrel
      (C := p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), v x₀))) (fun s t => ?_) hrelg
    · have := p1tt_dom_neck Hy f2 (s := s) (by linarith) (Or.inl (f10 rfl)) t
      rw [hpar0] at this ⊢
      exact this
    · obtain ⟨c1, c2, -⟩ := hlow _ hs₀V h0N₃ y hy
      rw [hpar0] at c1 c2
      exact ⟨p1ng1_ex_inj _ (c1.trans (hrel y).symm), p1ng1_ex_inj _ (c2.trans (hrelg y).symm)⟩
    · rw [hpar0]
      exact p1tt_cg_zero_pt rfl hk10 s t
  -- the new gluing parameter and the new point
  have hη₁a : η₁ ≤ saA1 hGC := min_le_left _ _
  have ha's : IsScSmooth (F := ScBanach.const ℂ) V₁
      (fun q : ((ScBanach.const ℂ).prod EU) 0 => (p1ttPar PA v q).1) := by
    have h1 : IsScSmooth (E := ScBanach.const (ℂ × W)) (F := ScBanach.const ℂ) univ
        (fun κ : ℂ × W => κ.1) :=
      IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiff_fst.contDiffOn
    exact h1.comp hV₁d (isScDomain_univ _) (hPs.of_subset hV₁d hV₁U) (mapsTo_univ _ _)
  set F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0 := fun q =>
    ((p1ttPar PA v q).1, p1NProj hA δ h0 hmono hD hGC hσD hβ (p1ttPar PA v q).1 (P q)) with hF
  have hπ : IsScSmooth V₁ (fun q : ((ScBanach.const ℂ).prod EU) 0 =>
      p1NProj hA δ h0 hmono hD hGC hσD hβ (p1ttPar PA v q).1 (P q)) :=
    p1ng1_proj_comp hA hD hGC hσD hδ0 hβ hV₁d ha's hPsm
      fun q hq => (hfac q (hV₁U hq)).2.2.2.2.1.trans_le hη₁a
  have hFs : IsScSmooth V₁ F := ha's.scPair hV₁d hπ
  have hπc : ContinuousOn (fun q : ((ScBanach.const ℂ).prod EU) 0 =>
      p1NProj hA δ h0 hmono hD hGC hσD hβ (p1ttPar PA v q).1 (P q)) V₁ :=
    hπ.isSc1.isSc0.continuousOn_base
  have hF0 : F ((0 : ℂ), x₀) = ((0 : ℂ), x₀') := by
    change ((p1ttPar PA v ((0 : ℂ), x₀)).1, p1NProj hA δ h0 hmono hD hGC hσD hβ
      (p1ttPar PA v ((0 : ℂ), x₀)).1 (P ((0 : ℂ), x₀))) = _
    rw [hbase, hpar0]
    exact Prod.ext rfl (p1NProj_zero hA δ h0 hmono hD hGC hσD hβ x₀')
  have hF02 : p1NProj hA δ h0 hmono hD hGC hσD hβ
      (p1ttPar PA v (((0 : ℂ), x₀) : ((ScBanach.const ℂ).prod EU) 0)).1
      (P ((0 : ℂ), x₀)) = x₀' := congrArg Prod.snd hF0
  -- the neighbourhood
  have hNo : ∀ {f : ((ScBanach.const ℂ).prod EU) 0 → EU 0}, ContinuousOn f V₁ →
      ∀ {N : Set (EU 0)}, IsOpen N → IsOpen (V₁ ∩ {q | f q ∈ N}) := fun {f} hf N hN =>
    hf.isOpen_inter_preimage hV₁o hN
  set V : Set (((ScBanach.const ℂ).prod EU) 0) :=
    ((V₁ ∩ {q | P q ∈ N₂}) ∩ (V₁ ∩ {q | p1NProj hA δ h0 hmono hD hGC hσD hβ
      (p1ttPar PA v q).1 (P q) ∈ N₂})) ∩ ((V₁ ∩ {q | q.2 ∈ N₁ ∩ N₃}) ∩
      {q | ‖q.1‖ < glSmall (2 * b₂ + 2)}) with hV
  have hVo : IsOpen V := ((hNo hPc' hN₂o).inter (hNo hπc hN₂o)).inter
    ((hNo continuous_snd.continuousOn (hN₁o.inter hN₃o)).inter
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const))
  have h0V : (((0 : ℂ), x₀) : ((ScBanach.const ℂ).prod EU) 0) ∈ V := by
    refine ⟨⟨⟨hs₀V, ?_⟩, hs₀V, ?_⟩, ⟨hs₀V, hr₀, h0N₃⟩, ?_⟩
    · change P ((0 : ℂ), x₀) ∈ N₂; rw [hbase]; exact hr₀'
    · change p1NProj hA δ h0 hmono hD hGC hσD hβ
        (p1ttPar PA v (((0 : ℂ), x₀) : ((ScBanach.const ℂ).prod EU) 0)).1 (P ((0 : ℂ), x₀)) ∈ N₂
      rw [hF02]; exact hr₀'
    · change ‖(0 : ℂ)‖ < _; rw [norm_zero]; exact glSmall_pos _
  have hVV : V ⊆ V₁ := fun q hq => hq.1.1.1
  have hVd : IsScDomain ((ScBanach.const ℂ).prod EU) V := p1nsi_isScDomain hVo
  -- the relation for `a ≠ 0`
  have hne : ∀ q ∈ V, q.1 ≠ 0 → ∀ y, p1NGl β (F q).1 (p1NPre p1NLoc (ηe (F q).2)) y =
      g (p1NGl β q.1 (p1NPre p1NLoc (ηe q.2))
        (p1Mob (p1ttCf k1 k2 dp (p1ttPar PA v q)) y)) := by
    intro q hq hq1 y
    obtain ⟨⟨⟨hq1V, hqP⟩, -, hqF⟩, ⟨-, hq2, hq3⟩, hqa⟩ := hq
    obtain ⟨f1, f2, f3, f4, f5, f8, f9, f10⟩ := hfac q (hV₁U hq1V)
    have ha' := f9 hq1
    obtain ⟨ζ, hN, hζ⟩ := hadm₁ q.2 hq2
    obtain ⟨ζ', hN', -⟩ := hadm₂ (P q) hqP
    obtain ⟨ζ'', hN'', -⟩ := hadm₂ _ hqF
    have hp12 : ‖(p1ttPar PA v q).1‖ < 1 / 2 :=
      (f5.trans_le hη₁a).trans_le (saA1_le_half hGC)
    have hq12 : ‖q.1‖ < 1 / 2 := hqa.trans_le (min_le_left _ _)
    have hR1 := lt_glLength hq1 hqa
    have hR2 := lt_glLength ha' (f5.trans_le (min_le_right _ _))
    have hb0 : bf (p1ttPar PA v q) ≠ 0 := by rw [f8]; exact hq1
    have hS := hSol' q (hV₁U hq1V)
    have key := p1tt_pre_rel_ne hGm hβ hW hA hD hGC hσD (p := p1ttPar PA v q) (x := q.2)
      (T := T q) (n := fun k => n k q) (g := g) Hy f2 ha' hp12 hs0X hs0Y hgs.continuous hO hOs
      (hB β) hb₀' hS hSn1 hσs hσh hN
      (fun s hs hsR t => (hN₃ _ hq3).2.2 β hβ _ _ ζ hN s hs hsR t) hN'
      (D := p1Mob (p1ttCf k1 k2 dp (p1ttPar PA v q))) (C := p1Mob (p1ttCg k1 k2 dm (p1ttPar PA v q)))
      (p1nf4Mu (p1ttCf k1 k2 dp) (p1ttPar PA v q)).continuous
      (fun s hs t => p1tt_dom_neck Hy f2 hs.1 (Or.inr hs.2) t)
      (p1tt_conj f3 ha' hb0 (Hy.cb _ f2)) (b₂ := b₂) (by rw [f8]; linarith)
      (by linarith) (fun y hy => (hlow q hq1V hq3 y hy).2.2.1)
      (fun y hy => (hlow q hq1V hq3 y hy).2.2.2) (fun y hy => (hlow q hq1V hq3 y hy).1)
      (fun y hy => (hlow q hq1V hq3 y hy).2.1)
      (by rw [f8]
          exact p1ng1_continuous_gl (p1NEta_spec hA δ h0 hmono hD q.2).1 hN hβ hq1 hq12)
      (p1ng1_continuous_gl (p1NEta_spec hA δ h0 hmono hD (P q)).1 hN' hβ ha' hp12) y
    rw [f8] at key
    exact (p1inw_gl_proj hA δ h0 hmono hD hGC hσD hβ hs1 ha' (f5.trans_le hη₁a) (P q) hN' hN''
      y).trans key
  refine ⟨V, hVo, h0V, F, hFs.of_subset hVd hVV, hF0,
    hPs.of_subset hVd (hVV.trans hV₁U), ⟨ε, h₁, Hy, fun q hq =>
      (hfac q (hV₁U (hVV hq))).2.1⟩, fun q hq => ?_⟩
  obtain ⟨f1, f2, f3, f4, f5, f8, f9, f10⟩ := hfac q (hV₁U (hVV hq))
  have hcq : sdnl_cZ q.1 = Complex.exp (2 * Real.pi * (dm (p1ttPar PA v q) -
      dp (p1ttPar PA v q))) * sdnl_cZ (F q).1 := by
    have := Hy.cb _ f2
    rw [f8] at this
    exact this
  refine ⟨f1, f5.trans_le hη₁a, hq.1.2.2, rfl, f4, f3, ?_, hcq,
    ⟨f10, fun e => by_contra fun h' => f9 h' e⟩, fun hq0 y => ?_, hne q hq⟩
  · have := congrArg (fun L => L (P q)) (p1NProj_idem hA δ h0 hmono hD hGC hσD hβ
      (f5.trans_le hη₁a))
    exact this
  · -- the limit `a → 0`
    obtain ⟨a, x⟩ := q
    obtain rfl : a = 0 := hq0
    obtain ⟨a, ha0, haV, hat⟩ := p1ng1_seq_zero (E := EU 0) hVo hq
    have hpx : p1ttPar PA v (((0 : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0) = ((0 : ℂ), v x) :=
      Prod.ext (f10 rfl) rfl
    have ht : Tendsto (fun i => ((a i, x) : ((ScBanach.const ℂ).prod EU) 0)) atTop
        (𝓝 ((0 : ℂ), x)) := hat.prodMk_nhds tendsto_const_nhds
    have htp : Tendsto (fun i => p1ttPar PA v ((a i, x) : ((ScBanach.const ℂ).prod EU) 0)) atTop
        (𝓝 (p1ttPar PA v ((0 : ℂ), x))) :=
      (hPc.continuousAt (hUo.mem_nhds (hV₁U (hVV hq)))).tendsto.comp ht
    have htF : Tendsto (fun i => (F (a i, x)).2) atTop (𝓝 (F ((0 : ℂ), x)).2) :=
      (hπc.continuousAt (hV₁o.mem_nhds (hVV hq))).tendsto.comp ht
    have hta : Tendsto (fun i => (F (a i, x)).1) atTop (𝓝 0) := by
      have := (continuous_fst.tendsto _).comp htp
      rw [hpx] at this
      exact this
    obtain ⟨ζ, hN, -⟩ := hadm₁ x hq.2.1.2.1
    choose ζ' hN' _ using fun i => hadm₂ _ (haV i).1.2.2
    have hf := fun i => hfac _ (hV₁U (hVV (haV i)))
    have hk0 : k1 (p1ttPar PA v (((0 : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0)) = 0 := by
      rw [hpx]; exact Hy.k1_zero _ f2.2
    have hz0 : (p1ttPar PA v (((0 : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0)).1 = 0 := f10 rfl
    have key := p1ng1_rel_zero hA δ h0 hmono hD hβ (g := g)
      (D := fun i => p1Mob (p1ttCf k1 k2 dp (p1ttPar PA v ((a i, x) : ((ScBanach.const ℂ).prod EU) 0))))
      (C := fun i => p1Mob (p1ttCg k1 k2 dm (p1ttPar PA v ((a i, x) : ((ScBanach.const ℂ).prod EU) 0))))
      (D₀ := p1Mob (p1ttCf k1 k2 dp (p1ttPar PA v ((0 : ℂ), x)))) 
      (C₀ := p1Mob (p1ttCg k1 k2 dm (p1ttPar PA v ((0 : ℂ), x))))
      htF ha0 (fun i => (hf i).2.2.2.2.2.2.1 (ha0 i)) hat hta hN hN' hgs.continuous
      (p1nf4Mu (p1ttCf k1 k2 dp) (p1ttPar PA v ((0 : ℂ), x))).continuous
      (fun y => (p1ng1_continuousAt_mob hcf f3 y).tendsto.comp htp)
      (fun y => (p1ng1_continuousAt_mob hcg f3 y).tendsto.comp htp)
      (p1nf4Mu (p1ttCg k1 k2 dm) (p1ttPar PA v ((0 : ℂ), x))).continuous
      (fun y hy => p1tt_cf_zero_pt2 hz0 hy) (fun y hy => p1tt_cg_zero_pt2 hz0 hk0 hy)
      (fun i z => by
        have e8 := (hf i).2.2.2.2.2.1
        have := p1tt_conj (hf i).2.2.1 ((hf i).2.2.2.2.2.2.1 (ha0 i)) (by rw [e8]; exact ha0 i)
          (Hy.cb _ (hf i).2.1) z
        rw [e8] at this
        exact this)
      (fun i y => hne _ (haV i) (ha0 i) y) y
    exact key

end Core

end GWMemoir
