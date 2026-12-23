import GWMemoir.P1Kd7

/-!
# The fibre maps along a lift with families of twists

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and Theorem 3.13 (p. 72).

* **`P1kdRg`**: the bound of the radii for the fibre maps between the charts on the chain over
  `a₁ = 0 ≠ a₂` and the charts on two spheres; `p1kd8_exists_rad`: it holds for all small radii;
* **`p1kd8_lift`**: along a lift `GWMemoir.P1hwLift` there are fibre maps which are the pull-back of
  the represented forms, for objects in the normal forms with one node;
* `p1kd8_marksT`, `P1kbOut.marks`, `P1kbInt.marks`: the two forms of the marked points at a triple
  point;
* `P1kdOut.int`: the relation holds along every isomorphism with the normal form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory
open GWMemoir.Neck.Trans257

noncomputable section

namespace GWMemoir

/-! ## 1. The bound of the radii -/

section Rad

variable (CT : NTChart sphTree2 ntCentre2) (C₀ : NTChart chain3 ntCentre3)

/-- The bound for one atlas `As` of the glued sphere and one bound `rb` of the gluing parameter:
the sections of the chart on two spheres and the glued sections of the chart on the chain. -/
structure P1kdRgOf (As : SectionAtlas (E := E2) sphere3 ncMU) (rb r : ℝ) : Prop where
  tree : P1kaRadOf (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) As rb r
  glued : ∀ (ξ : (ntEuSc (p1gCC C₀ CT)) 0) (a : ℂ) (v : (p1ccE1 (p1gCC C₀ CT)) 0), ‖ξ‖ < r →
    p1ccEt1 (p1gCC C₀ CT) v = p1tcGs a (ntocEta (p1gCC C₀ CT) ξ) →
    P1bwtRad (p1csA1_isStdNeck (p1gCC C₀ CT)) CT.δ CT.h0 CT.hmono (p1ccD1 (p1gCC C₀ CT)) As v rb ∧
      P1bwtNk (p1csA1_isStdNeck (p1gCC C₀ CT)) CT.δ CT.h0 CT.hmono (p1ccD1 (p1gCC C₀ CT)) v (1 / 8)

/-- **The bound of the radius** for the fibre maps between a chart on the chain and a chart on two
spheres. -/
def P1kdRg (r : ℝ) : Prop := ∃ (As : SectionAtlas (E := E2) sphere3 ncMU) (rb : ℝ),
  DiscsInCharts As ∧ 0 < rb ∧ P1kdRgOf CT C₀ As rb r

variable {CT C₀}

lemma P1kdRgOf.mono {As : SectionAtlas (E := E2) sphere3 ncMU} {rb r r' : ℝ}
    (h : P1kdRgOf CT C₀ As rb r) (hr : r' ≤ r) : P1kdRgOf CT C₀ As rb r' :=
  ⟨fun x hx => h.tree x (hx.trans_le hr), fun ξ a v hξ => h.glued ξ a v (hξ.trans_le hr)⟩

lemma P1kdRg.mono {r r' : ℝ} (h : P1kdRg CT C₀ r) (hr : r' ≤ r) : P1kdRg CT C₀ r' := by
  obtain ⟨As, rb, h1, h2, h3⟩ := h
  exact ⟨As, rb, h1, h2, h3.mono hr⟩

/-- Two radii have the same atlas and the same bound. -/
lemma P1kdRg.pair {r r' : ℝ} (h : P1kdRg CT C₀ r) (h' : P1kdRg CT C₀ r') :
    ∃ (As : SectionAtlas (E := E2) sphere3 ncMU) (rb : ℝ), DiscsInCharts As ∧ 0 < rb ∧
      P1kdRgOf CT C₀ As rb r ∧ P1kdRgOf CT C₀ As rb r' := by
  rcases le_total r r' with hr | hr
  · obtain ⟨As, rb, h1, h2, h3⟩ := h'
    exact ⟨As, rb, h1, h2, h3.mono hr, h3⟩
  · obtain ⟨As, rb, h1, h2, h3⟩ := h
    exact ⟨As, rb, h1, h2, h3, h3.mono hr⟩

/-- **The bound holds for all small radii.** -/
theorem p1kd8_exists_rad (hC1 : ∀ j, (p1gCC C₀ CT).A.s0 j = 1) (hT1 : ∀ j, (ntA2 CT).s0 j = 1)
    (hσ : ∃ e : (p1gCC C₀ CT).s = 2, (p1gCC C₀ CT).σ = ntSig3 ∘ Fin.cast e) :
    ∃ r > 0, P1kdRg CT C₀ r := by
  obtain ⟨As, hAs, -⟩ := p1brc14_exists_atlas
  obtain ⟨ε₁, hε₁, b₁, hb₁, -, H₁⟩ := p1bwt_exists_rad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) (p1nb_glueCharts CT) hT1 As
  obtain ⟨ε₂, hε₂, b₂, hb₂, -, H₂⟩ := p1bwt_exists_rad (p1csA1_isStdNeck (p1gCC C₀ CT)) CT.δ CT.h0
    CT.hmono (p1ccD1 (p1gCC C₀ CT)) (p1csA1_glueCharts (p1gCC C₀ CT)) (p1cc_s0A1 hC1) As
  obtain ⟨r₁, hr₁, K₁⟩ := p1bwt_C0_of_norm (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT)
    hε₁
  obtain ⟨r₂, hr₂, K₂⟩ := p1bwt_small_Gs (p1gCC C₀ CT) hσ hC1 hε₂
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, As, min b₁ b₂, hAs, lt_min hb₁ hb₂,
    fun x hx a ha hab => ?_, fun ξ a v hξ hv => ⟨fun b hb hbb => ?_, ?_⟩⟩
  · exact H₁ x (K₁ x (hx.trans_le (min_le_left _ _))) a ha (hab.trans_le (min_le_left _ _))
  · exact H₂ v (K₂ ξ a v (hξ.trans_le (min_le_right _ _)) hv).1 b hb
      (hbb.trans_le (min_le_right _ _))
  · exact (K₂ ξ a v (hξ.trans_le (min_le_right _ _)) hv).2

end Rad

/-! ## 2. The marked points and the relations -/

section Rel

variable {CT : NTChart sphTree2 ntCentre2}

/-- The marked points at a triple point. -/
lemma p1kd8_marksT {l κ : ℂ} (hl : l ≠ 0) (hκ : κ ≠ 0) (i : Fin 3) :
    p1ttU (p1tcMT l κ i) = p1kbG l κ i := by
  obtain ⟨m0, m1, m2⟩ := p1tcMT_U hl hκ
  fin_cases i
  · exact m0
  · exact m1
  · exact m2

lemma P1kbOut.marks {T : P1hdTw twoSpheres} {m m' : Fin 3 → S22} {Q Q' : Fin 3 → S2} {a : ℂ}
    {η : Section E2 twoSpheres} {w : (ntFib CT) 0} {d : ℝ} {α : StableMap omS2 3 3 d}
    {ζ : Form E2 α.dom} (H : P1kbOut CT T m Q a η w α ζ) (hm : m = m') (hQ : Q = Q') :
    P1kbOut CT T m' Q' a η w α ζ := by subst hm hQ; exact H

lemma P1kbInt.marks {T : P1hdTw twoSpheres} {m m' : Fin 3 → S22} {Q Q' : Fin 3 → S2} {a : ℂ}
    {η : Section E2 twoSpheres} {w : (ntFib CT) 0} {d : ℝ} {α : StableMap omS2 3 3 d}
    {ζ : Form E2 α.dom} (H : P1kbInt CT T m Q a η w α ζ) (hm : m = m') (hQ : Q = Q') :
    P1kbInt CT T m' Q' a η w α ζ := by subst hm hQ; exact H

/-- **The relation along every isomorphism**, for objects without automorphisms. -/
lemma P1kdOut.int {C : NTChart chain3 ntCentre3} {A : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)}
    {a : ℂ × ℂ} {η : Section E2 chain3.X} {w : (ntFib C) 0} {d : ℝ} {α : StableMap omS2 3 3 d}
    {ζ : Form E2 α.dom} (haut : ∀ g g' : α.Iso α, g = g') (H : P1kdOut C A τ a η w α ζ) :
    P1kdInt C A τ a η w α ζ where
  t00 h h' := by
    obtain ⟨F, F1, F2⟩ := H.t00 h h'
    exact ⟨F, F1.2, F2.int haut⟩
  t01 h h' := by
    obtain ⟨hm, F, F1, F2⟩ := H.t01 h h'
    exact ⟨hm, F, F1.2, F2.int haut⟩
  t10 h h' := by
    obtain ⟨hm, F, F1, F2⟩ := H.t10 h h'
    exact ⟨hm, F, F1.2, F2.int haut⟩
  t11 h h' := by
    obtain ⟨hm, F, F1, F2⟩ := H.t11 h h'
    exact ⟨hm, F, F1.2, F2.int haut⟩

end Rel

/-! ## 3. The fibre maps along a lift -/

section Lift

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck Bt}
  {hDB : P1NDense hB C.δ C.h0 C.hmono} {hGC : GlueCharts Bt} {hσD : P1NSigDisc Bt}
  (hsB : ∀ j, Bt.s0 j = 1) (hδ : ∀ m, C.δ m < 2 * Real.pi)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V W) 0

variable {m : ℂ → Fin 3 → ℂ} {T : Q → P1hdTw twoSpheres} {T' : ℂ → P1hdTw twoSpheres}
  {Λ : Set Q} {Λ' : Set ℂ} {ρ ρ' : ℝ} {N₂ : Set (EB 0)} {a : SS → ℂ} {l : SS → Q} {x : SS → EA 0}
  {w : SS → Fin 3 → ℂ} {s₀ : SS} {x₀' : EB 0} {K₀ : ℂ} {V₁ : Set SS} {P : SS → ℂ × P1tcW}
  {K : SS → ℂ} {X : SS → EB 0}

include hC1 hG hs1 hsB hδ in
/-- **The fibre maps along a lift.**  Near a point over `a = 0` there is an sc-smooth family `Tf` of
operators such that, for objects without automorphisms, a form represented by `u` in the normal form
of the source has the pull-back represented by `Tf(s) u` in the normal form of the target. -/
theorem p1kd8_lift (HT : P1hwTw T Λ ρ) (HT' : P1hwTw T' Λ' ρ')
    (L : P1hwLift (S := parDom V W) hA hD hB hDB hGC hσD isCutoff_stdCutoff m T T' Λ' N₂
      a l x w s₀ x₀' K₀ V₁ P K X)
    (has : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) V₁ a)
    (hls : IsScSmooth (E := parDom V W) (F := ScBanach.const Q) V₁ l) (hlΛ : ∀ s ∈ V₁, l s ∈ Λ)
    (hxs : IsScSmooth (E := parDom V W) (F := EA) V₁ x)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) {rb : ℝ} (hrb : 0 < rb)
    (hr : P1bwtRad hA C.δ C.h0 C.hmono hD As (x s₀) rb)
    (hr' : P1bwtRad hB C.δ C.h0 C.hmono hDB As x₀' rb)
    (hsm : ∀ᶠ y in 𝓝 (x s₀), P1bxSmN C.δ C.h0 C.hmono hA hD y) :
    ∃ (G : Set SS) (Tf : SS → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G ∧ s₀ ∈ G ∧ G ⊆ V₁ ∧
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G Tf ∧
      ∀ s ∈ G, ‖a s‖ < 1 / 2 ∧ ‖(P s).1‖ < 1 / 2 ∧
      ∀ {d : ℝ} {α α' : StableMap omS2 3 3 d}, (∀ g g' : α.Iso α', g = g') →
        P1NMarkAdm (fun i => (Sum.inr (p1ttU (m (K s) i)) : S22)) →
        ((P s).1 ≠ 0 → Injective fun i => p1ng1Inv (nodeSa_c (P s).1) (p1ttU (m (K s) i))) →
        ∀ (g : α.Iso α') (u : (ntFib C) 0) (ζ : Form E2 α.dom),
          P1kbOut C (T (l s)) (fun i => Sum.inr (p1ttU (w s i)))
            (fun i => p1ng1Inv (nodeSa_c (a s)) (p1ttU (w s i))) (a s)
            (p1NEta hA C.δ C.h0 C.hmono hD (x s)) u α ζ →
          P1kbInt C (T' (K s)) (fun i => Sum.inr (p1ttU (m (K s) i)))
            (fun i => p1ng1Inv (nodeSa_c (P s).1) (p1ttU (m (K s) i))) (P s).1
            (p1NEta hB C.δ C.h0 C.hmono hDB (X s)) (Tf s u) α' (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨g₀, Λg, h₁, G₀, B, N, Ψp, Ψm, hm, hG₀, Tr, hdisc⟩ :=
    p1kd6_exists_tr C HT HT' L has hls hlΛ hxs
  obtain ⟨b₀, hbs, hb₀, -⟩ := p1ng1_exists_bg hA C.δ C.h0 C.hmono (hs1 _) (hs1 _) hδ
  have ha₀ : a s₀ = 0 := (L.zero_iff s₀ L.mem).2 L.par_base
  obtain ⟨G, Tf, g1, g2, g3, g4, g5⟩ := p1hn_exists C hC1 hAs hA hD hG hs1 hB hDB hGC hsB Tr hb₀ hbs
    hrb hm ha₀ hr (by rw [L.base]; exact hr') hsm
  refine ⟨G, Tf, g1, g2, g3.trans hG₀, g4, fun s hs => ⟨Tr.neck.lt_half s (g3 hs),
    Tr.neck.lt_half' s (g3 hs), fun {d α α'} huniq hm' hQ' g u ζ hζ => ?_⟩⟩
  have hsV := hG₀ (g3 hs)
  have hz := L.zero_iff s hsV
  refine p1kb7_out_int C hA hD hB hDB huniq (p1kd6_rel C L hsV) hz (Tr.neck.lt_half s (g3 hs))
    (Tr.neck.lt_half' s (g3 hs)) (hdisc s (g3 hs)) (fun k => p1tt_cf_zero_at (hz.1 k))
    (fun k => by rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at (hz.1 k)) hm' hQ' (fun _ i => ?_)
    (fun k i => ?_) (g5 s hs u) hζ g
  · exact congrArg Sum.inr (L.marks s hsV i)
  · exact (L.conj s hsV k _).trans (congrArg _ (L.marks s hsV i))

end Lift

end GWMemoir
