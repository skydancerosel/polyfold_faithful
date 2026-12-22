import GWMemoir.P1BunWa3
import GWMemoir.P1BunWa8

/-!
# The pull-back of forms along a lift between two one-node normal forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70) and Lemma 3.17 (pp. 72–74).

* `P1tc1Lift.restrict`: a lift on a smaller open set;
* `p1bwt_neck_X`, **`p1bwt_small_Gs`**: the glued sections of a corner chart at `B ∼ C` are close
  to `(id, e₂)` and have a reading `≤ 1/8` at the node `A ∼ B`, below one radius, for all `a₂`;
* `P1bwtCore`, **`p1bwt_exists_core`**: near a point over `a = 0` with small sections there is an
  sc-smooth family of maps of the fibre which represents the pull-back of forms along every
  isomorphism of the objects in one-node normal form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Restriction of a lift -/

section Restrict

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB δ h0 hmono} {hGC : GlueCharts B} {hσD : P1NSigDisc B}
  {β : ℝ → ℝ} {hβ : IsCutoff β}

theorem P1tc1Lift.restrict {m : ℂ → Fin 3 → ℂ} {c c' : p1Conf3}
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} {S : ScBanach} {a : S 0 → ℂ}
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} {w : S 0 → Fin 3 → ℂ} {s₀ : S 0}
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} {e f : p1Conf3} {K₀ : ℂ} {V V' : Set (S 0)}
    {P : S 0 → ℂ × P1tcW} {K : S 0 → ℂ} {X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0}
    (L : P1tc1Lift hA hD hB hDB hGC hσD hβ m c c' N₂ a x w s₀ x₀' e f K₀ V P K X)
    (hV' : IsOpen V') (hs : s₀ ∈ V') (hsub : V' ⊆ V) :
    P1tc1Lift hA hD hB hDB hGC hσD hβ m c c' N₂ a x w s₀ x₀' e f K₀ V' P K X where
  isOpen := hV'
  mem := hs
  par_smooth := L.par_smooth.of_subset (p1nsi_isScDomain hV') hsub
  K_smooth := L.K_smooth.of_subset (p1nsi_isScDomain hV') hsub
  smooth := L.smooth.of_subset (p1nsi_isScDomain hV') hsub
  par_base := L.par_base
  K_base := L.K_base
  base := L.base
  D_base := L.D_base
  C_base := L.C_base
  neck := by
    obtain ⟨M, Vw, h1, ε, h₁, h2, h3⟩ := L.neck
    exact ⟨M, Vw, h1, ε, h₁, h2, fun s h => h3 s (hsub h)⟩
  la s h := L.la s (hsub h)
  fst_lt s h := L.fst_lt s (hsub h)
  K_ne s h := L.K_ne s (hsub h)
  snd_mem s h := L.snd_mem s (hsub h)
  proj s h := L.proj s (hsub h)
  zero_iff s h := L.zero_iff s (hsub h)
  par_eq s h := L.par_eq s (hsub h)
  eta_zero s h := L.eta_zero s (hsub h)
  marks s h := L.marks s (hsub h)
  rel_zero_main s h := L.rel_zero_main s (hsub h)
  rel_zero_ghost s h := L.rel_zero_ghost s (hsub h)
  rel_ne s h := L.rel_ne s (hsub h)
  conj s h := L.conj s (hsub h)

end Restrict

/-! ## 2. The size of the glued sections -/

section Size

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)

lemma P1bwtC0.mono {x : (p1NEuSc hA δ h0 hmono hD) 0} {ε ε' : ℝ}
    (h : P1bwtC0 hA δ h0 hmono hD x ε) (hε : ε ≤ ε') : P1bwtC0 hA δ h0 hmono hD x ε' :=
  ⟨fun y => (h.1 y).trans_le hε, fun y => (h.2 y).trans_le hε⟩

/-- **The reading at the node** of `η_v`, if `η_v = η_x` on the main sphere for a small `x` and
`‖η_v‖ ≤ ε` on the ghost sphere. -/
theorem p1bwt_neck_X (hs0 : ∀ j, 1 ≤ A.s0 j) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ r > 0, ∀ x v : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      (∀ y, p1NEta hA δ h0 hmono hD v (Sum.inl y) = p1NEta hA δ h0 hmono hD x (Sum.inl y)) →
      (∀ y, ‖(p1NEta hA δ h0 hmono hD v (Sum.inr y) : E2)‖ ≤ ε) →
      P1bwtNk hA δ h0 hmono hD v ε := by
  obtain ⟨r, hr, h⟩ := p1bwt_exists_neck hA δ h0 hmono hD hs0 hε (by linarith)
  refine ⟨r, hr, fun x v hx hl hg => ?_⟩
  obtain ⟨ζ₁, hN₁, hζ₁⟩ := h x hx
  have e : p1NEta hA δ h0 hmono hD (v - x) =
      p1NEta hA δ h0 hmono hD v - p1NEta hA δ h0 hmono hD x := p1cc_eta_sub hA δ h0 hmono hD v x
  have e' : p1NEta hA δ h0 hmono hD x + p1NEta hA δ h0 hmono hD (v - x) =
      p1NEta hA δ h0 hmono hD v := by rw [e]; exact add_sub_cancel _ _
  obtain ⟨ζ₂, hN₂, hζ₂⟩ := p1cc_neck_ghost hA hD hs0 (v - x) (fun y => by
      rw [e]; exact sub_eq_zero.2 (hl y)) fun y => by
    rw [e]
    have h1 := hζ₁ (Sum.inr y)
    rw [hN₁.ghost y] at h1
    refine lt_of_le_of_lt (norm_sub_le (p1NEta hA δ h0 hmono hD v (Sum.inr y) : E2)
      (p1NEta hA δ h0 hmono hD x (Sum.inr y) : E2)) ?_
    linarith [hg y]
  have hs : ∀ z, ‖ζ₁ z + ζ₂ z‖ ≤ ε := fun z => by
    rcases z with y | y
    · rw [hζ₂, add_zero]; exact hζ₁ _
    · rw [hN₁.ghost y, hN₂.ghost y]
      have := hg y
      rw [← e'] at this
      exact this
  have hrep := (p1NEta_spec hA δ h0 hmono hD v).2.2.1
  rw [← e'] at hrep
  refine ⟨_, ?_, hs⟩
  rw [← e']
  exact p1cc_neck_add hA hs0 hN₁ hN₂ hrep fun z => (hs z).trans_lt (by linarith)

end Size

section Corner

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)

include hσ hs1 in
/-- **The glued sections of a corner chart are small**, below one radius for all `a₂`. -/
theorem p1bwt_small_Gs {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ (ξ : (ntEuSc C) 0) (a : ℂ)
    (v : (p1ccE1 C) 0), ‖ξ‖ < r → p1ccEt1 C v = p1tcGs a (ntocEta C ξ) →
      P1bwtC0 (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) v ε ∧
        P1bwtNk (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) v (1 / 8) := by
  -- `exp_{e₂}(b)` is close to `e₂` for small `b`
  obtain ⟨t, ht, hex⟩ : ∃ t > 0, ∀ b : E2, ‖b‖ < t → dist (p1NLoc.ex ⟨pt 2, b⟩) (pt 2) < ε := by
    have he : ∀ b : E2, p1NLoc.ex (⟨pt 2, b⟩ : TangentBundle 𝓘(ℝ, E2) S2) =
        (φp).symm (φp (pt 2) + b) := fun b => by
      refine (p1by_add_ghost b).2.trans ?_
      rw [p1by_tcc_self]
    have hc : ContinuousAt (fun b : E2 => (φp).symm (φp (pt 2 : S2) + b)) 0 := by
      refine ContinuousAt.comp (g := (φp).symm) ?_ (by fun_prop)
      rw [add_zero]
      exact continuousAt_extChartAt_symm (I := 𝓘(ℝ, E2)) (pt 2 : S2)
    obtain ⟨t, ht, h⟩ := Metric.continuousAt_iff.1 hc ε hε
    refine ⟨t, ht, fun b hb => ?_⟩
    have h1 := h (x := b) (by rwa [dist_zero_right])
    rw [add_zero, extChartAt_to_inv] at h1
    rwa [he]
  obtain ⟨r₁, hr₁, h₁⟩ := p1bwt_C0_of_norm (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) hε
  obtain ⟨r₂, hr₂, h₂⟩ := p1bwt_neck_X (p1csA1_isStdNeck C) (δ := C.δ) (h0 := C.h0)
    (hmono := C.hmono) (p1ccD1 C) (fun j => (p1cc_s0A1 hs1 j).ge) (ε := 1 / 8) (by norm_num)
    (by norm_num)
  obtain ⟨r₃, hr₃, h₃⟩ := p1cc_exists_ghost C (ε := min (t / 2) (1 / 8))
    (lt_min (half_pos ht) (by norm_num))
  have hOc : Continuous fun x : (ntEuSc C) 0 => p1ccOA hσ 0 x := (p1ccOA hσ 0).continuous
  obtain ⟨r₄, hr₄, h₄⟩ := Metric.eventually_nhds_iff.1 ((hOc.norm.continuousAt (x := 0)).eventually
    (gt_mem_nhds (by rw [map_zero, norm_zero]; exact lt_min hr₁ hr₂ :
      ‖p1ccOA hσ 0 (0 : (ntEuSc C) 0)‖ < min r₁ r₂)))
  refine ⟨min r₃ r₄, lt_min hr₃ hr₄, fun ξ a v hξ hv => ?_⟩
  have k1 := h₄ (by rw [dist_zero_right]; exact hξ.trans_le (min_le_right _ _))
  have hl : ∀ y, p1ccEt1 C v (Sum.inl y) = p1ccEt1 C (p1ccOA hσ 0 ξ) (Sum.inl y) := fun y => by
    rw [hv, p1ccOA_eta]; rfl
  have hr : ∀ y, ‖(p1ccEt1 C v (Sum.inr y) : E2)‖ ≤ min (t / 2) (1 / 8) := fun y => by
    rw [hv]
    refine p1tc1_G_le (fun z => ?_) _
    rcases z with z | z
    · exact (h₃ ξ (hξ.trans_le (min_le_left _ _)) 1 (by decide) _).le
    · exact (h₃ ξ (hξ.trans_le (min_le_left _ _)) 2 (by decide) _).le
  refine ⟨⟨fun y => ?_, fun y => ?_⟩, h₂ _ v (k1.trans_le (min_le_right _ _)) hl fun y =>
    (hr y).trans (min_le_right _ _)⟩
  · have h := (h₁ _ (k1.trans_le (min_le_left _ _))).1 y
    have e : p1NPre p1NLoc (p1ccEt1 C v) (Sum.inl y) =
        p1NPre p1NLoc (p1ccEt1 C (p1ccOA hσ 0 ξ)) (Sum.inl y) :=
      congrArg (fun b : E2 => p1NLoc.ex ⟨y, b⟩) (hl y)
    exact (congrArg (fun q : S2 => dist q y < ε) e).mpr h
  · exact hex _ (lt_of_le_of_lt ((hr y).trans (min_le_left _ _)) (half_lt_self ht))

end Corner

/-! ## 3. The pull-back of forms along a lift -/

section Core

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono) (hGC : GlueCharts Bt) (hσD : P1NSigDisc Bt)

/-- **The fibre maps along the lifts with small sections.** For every lift near `s₀` over `a = 0`
whose sections at `s₀` are `ε`-close to `(id, e₂)`, with a reading `≤ 1/8` of the source section
at the node, there is an sc-smooth family `T'(q)` near `s₀` such that `T'(q) u` represents the
pull-back of `ζ` along every isomorphism `g` when `u` represents `ζ` (in one-node normal form). -/
def P1bwtCore (ε : ℝ) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : ScBanach} {m : ℂ → Fin 3 → ℂ} {c c' : p1Conf3}
    {N₂ : Set ((p1NEuSc hB C.δ C.h0 C.hmono hDB) 0)} {a : (parDom V W) 0 → ℂ}
    {x : (parDom V W) 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}
    {w : (parDom V W) 0 → Fin 3 → ℂ} {s₀ : (parDom V W) 0}
    {x₀' : (p1NEuSc hB C.δ C.h0 C.hmono hDB) 0} {e f : p1Conf3} {K₀ : ℂ}
    {V₁ : Set ((parDom V W) 0)} {P : (parDom V W) 0 → ℂ × P1tcW} {K : (parDom V W) 0 → ℂ}
    {X : (parDom V W) 0 → (p1NEuSc hB C.δ C.h0 C.hmono hDB) 0},
    P1tc1Lift hA hD hB hDB hGC hσD isCutoff_stdCutoff m c c' N₂ a x w s₀ x₀' e f K₀ V₁ P K X →
    IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) V₁ a →
    IsScSmooth (E := parDom V W) (F := p1NEuSc hA C.δ C.h0 C.hmono hD) V₁ x →
    a s₀ = 0 → P1bwtC0 hA C.δ C.h0 C.hmono hD (x s₀) ε →
    P1bwtNk hA C.δ C.h0 C.hmono hD (x s₀) (1 / 8) →
    P1bwtC0 hB C.δ C.h0 C.hmono hDB (X s₀) ε →
    ∃ (G : Set ((parDom V W) 0)) (T : (parDom V W) 0 → (ntFib C) 0 →L[ℝ] (ntFib C) 0),
      IsOpen G ∧ s₀ ∈ G ∧ G ⊆ V₁ ∧ P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G T ∧
      ∀ q ∈ G, (∀ u, p1b3Rho C (fun _ => (P q).1) 0 (T q u) = T q u) ∧
        ∀ {d : ℝ} {α α' : StableMap omS2 3 3 d}, (∀ g g' : α.Iso α', g = g') →
          ∀ (u : (ntFib C) 0) (ζ : Form E2 α.dom),
            P1bwtOut C c (a q) (p1NEta hA C.δ C.h0 C.hmono hD (x q)) (w q) α u ζ →
            ∀ g : α.Iso α', P1bwtInt C c' (P q).1 (p1NEta hB C.δ C.h0 C.hmono hDB (X q))
              (m (K q)) α' (T q u) (g.symm.φ.pullbackForm ζ)

/-- **The fibre maps exist.** -/
theorem p1bwt_exists_core (hC1 : ∀ o, C.A.s0 o = 1) (hL : C.L = p1NLoc)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (hGA : GlueCharts A)
    (hs1 : ∀ j, A.s0 j = 1) (hsB : ∀ j, Bt.s0 j = 1) (hδ : ∀ m, C.δ m < 2 * Real.pi) :
    ∃ ε > 0, P1bwtCore C hA hD hB hDB hGC hσD ε := by
  obtain ⟨ε, hε, H⟩ := p1bwt_exists_lift C hC1 hAs hA hD hGA hs1 hB hDB hGC hσD hsB hδ
  refine ⟨ε, hε, ?_⟩
  intro V _ _ _ W m c c' N₂ a x w s₀ x₀' e f K₀ V₁ P K X L ha hx ha0 h1 h2 h3
  obtain ⟨G₀, T, hG₀, hs₀, hGV, hT, HT⟩ := H L ha hx ha0 h1 h2 h3
  -- the projections at the gluing parameter of the image
  have hP1 : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) V₁ fun q => (P q).1 :=
    IsScSmooth.comp (p1nsi_isScDomain L.isOpen) (isScDomain_univ _)
      ((ScOperator.ofConst (ContinuousLinearMap.fst ℝ ℂ P1tcW)).isScSmooth
        (isScDomain_univ _)) L.par_smooth (mapsTo_univ _ _)
  set G : Set ((parDom V W) 0) := G₀ ∩ (V₁ ∩ {q | ‖(P q).1‖ < ntSpA1 C}) with hGdef
  have hG : IsOpen G := hG₀.inter
    ((hP1 0).continuousOn_base.isOpen_inter_preimage L.isOpen
      (isOpen_lt continuous_norm continuous_const : IsOpen {b : ℂ | ‖b‖ < ntSpA1 C}))
  have hGs : s₀ ∈ G := ⟨hs₀, L.mem, by
    change ‖(P s₀).1‖ < _
    rw [L.par_base, norm_zero]; exact ntSpA1_pos C⟩
  have hGd : IsScDomain (parDom V W) G := p1nsi_isScDomain hG
  set b : (parDom V W) 0 → (Fin sphTree2.k → ℂ) := fun q _ => (P q).1 with hb
  have hbs : IsScSmooth (E := parDom V W) (F := ScBanach.const (Fin sphTree2.k → ℂ)) G b :=
    IsScSmooth.comp hGd (isScDomain_univ _)
      ((ScOperator.ofConst (ContinuousLinearMap.pi fun _ : Fin sphTree2.k =>
        ContinuousLinearMap.id ℝ ℂ)).isScSmooth (isScDomain_univ _))
      (hP1.of_subset hGd fun q hq => hq.2.1) (mapsTo_univ _ _)
  have hbr : ∀ q ∈ G, ‖b q‖ < (p1b3Fam C).r := fun q hq =>
    lt_trans ((pi_norm_lt_iff (ntSpA1_pos C)).2 fun _ => hq.2.2) (p1bc_ntSpA1_lt_ntA0 C)
  have hP := p1by_fib_P (V' := V) (W := W) (p1b3Fam C) hG hbs hbr
  refine ⟨G, fun q => ((p1b3Rho C (b q) 0 : (ntFib C) 0 →L[ℝ] (ntFib C) 0)).comp (T q), hG, hGs,
    fun q hq => hq.2.1, P1BvFib.comp hG hP (hT.mono hG inter_subset_left), fun q hq =>
      ⟨fun u => p1b3Rho_idem C _ _, fun {d α α'} huniq u ζ hζ g => ?_⟩⟩
  obtain ⟨k1, k2, k3, k4⟩ := HT q hq.1
  have hqV := hq.2.1
  exact p1bwt_geo hL hC1 huniq (L.zero_iff q hqV) k1 k2 hq.2.2
    (e := p1ttCf p1tcK1 p1tcK2 p1tcDp (P q)) (f := p1ttCg p1tcK1 p1tcK2 p1tcDm (P q))
    (L.marks q hqV)
    (fun h => ⟨(k3 h).1, (k3 h).2, L.rel_zero_main q hqV h, L.rel_zero_ghost q hqV h⟩)
    (fun h => ⟨L.rel_ne q hqV h, L.conj q hqV h⟩) (fun _ z => p1bwt_unit hL _ z) (k4 u) hζ g

end Core

end GWMemoir
