import SFT.Perturbation.StraightMembersDec
import SFT.Perturbation.StraightMembersValue
import SFT.Perturbation.ProductPositionRetr
import SFT.Perturbation.VisibleLimitsFinal
import SFT.Perturbation.ProductPositionCylVarTransition

/-!
# The straightened member of a chart

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12 and 13.

**`exists_straightPoint`**: let `X` be a chart whose centre has one floor. For large `ℓ` and all `(τ, q)` near `(τ₀, center)` there is a parameter `q'` of `X`, near the centre, with the domain of `q`, whose map is that of `q`, straightened at the depth `ℓ` at the free punctures. It satisfies the constraints and has the levels of the chart, since the map is unchanged at the anchors and at the points with constraints.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {X : ChartData δ}

/-- A building with one floor has no interface pairs. -/
theorem isEmpty_ifacePair (hr : X.B.top = 0) : IsEmpty (IfacePair X.B) := ⟨fun ⟨⟨a, b⟩, _, h⟩ => by
  have h1 := X.hB.floor_le a
  have h2 := X.hB.floor_le b
  simp only at h
  omega⟩

/-- The value of the glued map of a parameter at `y`. -/
theorem glueAt_eq_repVal (x : X.Sp 0) {k : ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c)) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) :
    glueAt X.β X.𝓕.𝔅 X.L hk x.1 y = repVal X.𝓕.𝔅 X.L X.β x.1 y := vecGlue_proj (U := fun y' => shiftedMap X.𝓕.𝔅 X.L x.1 ⟨y.1, y'⟩) X.hβ hy

variable (X) in
/-- The building of the chart as a part of itself. -/
theorem isRestr_id : X.B.IsRestr X.B id where
  emb := ⟨.id, contMDiff_id, fun _ => ⟨id, fun _ => rfl, contMDiffAt_id⟩, fun y v => by
    rw [show tm (NodedSurface.sigma X.Y) (NodedSurface.sigma X.Y) id y = ContinuousLinearMap.id ℝ E2 from mfderiv_id]; rfl⟩
  posAll _ := Iff.rfl
  negAll _ := Iff.rfl
  mark _ := Iff.rfl
  special _ := Iff.rfl
  node _ _ h := h
  orbit _ := rfl
  a _ := rfl
  u _ := rfl
  angle y y' _ _ := by
    have h : ∀ z, tm (NodedSurface.sigma X.Y) (NodedSurface.sigma X.Y) id z = ContinuousLinearMap.id ℝ E2 := fun z => mfderiv_id
    rw [h, h]; exact (preimage_id (s := X.B.angle y y')).symm

variable (X) in
/-- The anchors and the points with constraints. -/
def ctrPts : Set (NodedSurface.sigma X.Y).S := X.K.pts ∪ ⋃ i, X.A.Υ i

theorem core_ctrPts : Core X (ctrPts X) := by
  refine ⟨(X.K.pts.finite_toSet.union (finite_iUnion fun i => (X.A.Υ i).finite_toSet)).isCompact, fun x hx h => ?_⟩
  have h1 : x ∉ X.B.special := by
    rcases hx with hx | hx
    · exact (X.con x hx).1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact (X.anchor_spec i x hi).2
  exact h1 (h.elim (fun h => BuildingData.punct_subset_special h) Or.inr)

/-- The levels and the constraints depend only on the map at these points. -/
theorem level_congr {q q' : X.Sp 0} (h : EqOn (uOf q') (uOf q) (ctrPts X)) : X.level q' = X.level q := by
  funext i
  refine congrArg _ (Finset.sum_congr rfl fun x hx => congrArg Prod.fst (h (Or.inr (mem_iUnion.2 ⟨i, hx⟩))))

theorem sat_congr {q q' : X.Sp 0} (h : EqOn (uOf q') (uOf q) (ctrPts X)) (hs : X.K.Sat X.L X.hB q.1.2.2) : X.K.Sat X.L X.hB q'.1.2.2 := fun z hz => by
  have h1 : mapOf δ X.𝓕.𝔅 X.L X.hB q'.1.2.2 z = mapOf δ X.𝓕.𝔅 X.L X.hB q.1.2.2 z := h (Or.inl hz)
  have h2 : anchorLevel X.𝓕.𝔅 X.L X.hB X.A q'.1.2.2 = anchorLevel X.𝓕.𝔅 X.L X.hB X.A q.1.2.2 := level_congr h
  rw [h1, h2]; exact hs z hz

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)} (hOΛ : ∀ c, IsOpen (OΛ c)) {τ₀ : Λ} (h₀ : ∀ c, (τ₀, 0) ∈ OΛ c)
  [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q] {Θ : RN X.N → RN (stdChoice E Q).N} (hΘs : ContDiff ℝ ∞ Θ) (hΘ : ∀ q, Θ (X.L.emb q) = (stdChoice E Q).emb q)
  {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z)

include hOΛ h₀ hΘs hΘ hΓ in
/-- **The straightened member.** `r`, `a` and `v` are those of `q`, the map is the same on `K`, and at all points it is the map of the piece. -/
theorem exists_straightPoint (hr : X.B.top = 0) {K : Set (NodedSurface.sigma X.Y).S} (hK : Core X K) {U : Set (X.Sp 0)} (hU : U ∈ 𝓝 X.center) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ hz : z.2 ∈ X.O, ∃ (q' : X.Sp 0) (hq' : q' ∈ X.O), q' ∈ U ∧ q'.1.1 = z.2.1.1 ∧ q'.1.2.1 = z.2.1.2.1 ∧ q'.2 = z.2.2 ∧ EqOn (uOf q') (uOf z.2) K ∧
      ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q'.1), y ∉ X.B.punct → X.L.tgt (mval q' hq' y) = pieceVal X.L X.β (idnS X hOΛ h₀) (fun _ => univ) (fun P => stdLoop P.1) Θ Γf Γf' X.𝓕.𝔅 id ℓ z y := by
  classical
  have := isEmpty_ifacePair hr
  have hK₁ : Core X (K ∪ ctrPts X) := ⟨hK.1.union core_ctrPts.1, fun x hx => hx.elim (hK.2 x) (core_ctrPts.2 x)⟩
  obtain ⟨W₀, Q₀, hW₀, near, vals, core⟩ := exists_pieceChoice (L := X.L) (β := X.β) (A := fun _ => univ) (idnS X hOΛ h₀) (ContinuousLinearMap.id ℝ X.𝓕.DefPar) (fun P => stdLoop P.1) Θ Γf Γf' X.hB (isRestr_id X)
    (fun _ _ _ _ => rfl) ⟨rfl, fun _ => rfl⟩ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => mem_univ _) X.hβ X.hβ X.h₀ hΘs hΘ hOΛ hΓ X.h₀
  obtain ⟨T, hT, M, hM, hcore⟩ := core _ hK₁.1 hK₁.2
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (visible_center' hK₁))
  obtain ⟨ρ, hρ, hb1, hb2⟩ := X.retr.exists_ball X.center_mem hε
  obtain ⟨ℓ₀, hval⟩ := eventually_pieceVal_idn hOΛ h₀ hΘ hΓ hr
  have hvis := visible_center' hK₁
  filter_upwards [near _ (inter_mem (ball_mem_nhds _ hρ) hvis), vals, hcore, eventually_ge_atTop ℓ₀] with ℓ a1 ⟨O, hO₀, hP⟩ a3 a4
  filter_upwards [a1, hP.isOpen.mem_nhds hO₀, prod_mem_nhds hT hM, hval ℓ a4, eventually_sumVal_idn hOΛ h₀, (continuous_snd.tendsto (τ₀, X.center)).eventually hvis] with z b1 b2 b3 b4 b5 b6 hz
  obtain ⟨c1, c2, c3, -, c5⟩ := a3 z.1 b3.1 z.2 b3.2
  set q₁ : X.Sp 0 := Q₀ ℓ z with hq₁
  have hsh : ∀ (r : Fin X.B.top → ℝ) (i : Fin (X.B.top + 1)), gluedShift r i = 0 := fun r i => gluedShift_of_zero (fun j => absurd j.2 (by omega)) i
  have e1 : q₁.1.1 = z.2.1.1 := funext fun j => absurd j.2 (by omega)
  have e2 : q₁.1.2.1 = z.2.1.2.1 := by
    refine (show q₁.1.2.1 = nodeB (idnS X hOΛ h₀) id z from c2).trans (funext fun k => ?_)
    obtain ⟨c, x, h1, h2, -⟩ := exists_nodeImage X.hB (isRestr_id X) k
    rw [nodeB_eq _ _ k h1]
    change glPar z.2.1 (Sym2.map (Sigma.mk c) (nodeOf x).1) = _
    have h3 : Sym2.map (Sigma.mk c) (nodeOf x).1 = k.1 :=
      (show Sym2.map (Sigma.mk c) (nodeOf x).1 = s(id (nodeL k), id (nodeR k)) by rw [h1, h2, nodeOf_eq]; rfl).trans (node_mk k)
    exact (congrArg (glPar z.2.1) h3).trans (glPar_node _ k)
  have e3 : q₁.2 = z.2.2 := c3
  have hdom : gluePar q₁.1 = gluePar z.2.1 := gluePar_congr_a e2
  -- the maps agree on the compact set
  have hu : EqOn (uOf q₁) (uOf z.2) (K ∪ ctrPts X) := fun y hy => by
    obtain ⟨d1, d2⟩ := b6 y hy
    obtain ⟨f1, f2⟩ := b5 y d1
    have hp : y ∉ X.B.punct := fun h => hK₁.2 y hy (Or.inl h)
    rw [hsh, tShift_zero] at d2
    rw [hsh, neg_zero, tShift_zero, d2] at f1 f2
    refine (c5 y hy).trans (mixVal_eq _ Θ X.hB hΘ (hK₁.2 y hy) f1 f2 ?_)
    rw [← d2, repVal_eq_mval hz d1 hp]
    exact mem_range_self _
  have hlev : X.toLevel q₁ = q₁ := toLevel_eq ((level_congr (hu.mono subset_union_right)).trans (level_eq hz))
  have hsat : X.K.Sat X.L X.hB (X.toLevel q₁).1.2.2 := by rw [hlev]; exact sat_congr (hu.mono subset_union_right) (sat_of_mem hz)
  have hU₁ : q₁ ∈ X.retr.U := hb1 _ b1.1 fun m => absurd m.2 (by omega)
  have hv : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q₁.1), y ∉ X.B.punct → glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO q₁) q₁.1 y = pieceVal X.L X.β (idnS X hOΛ h₀) (fun _ => univ) (fun P => stdLoop P.1) Θ Γf Γf' X.𝓕.𝔅 id ℓ z y :=
    fun y hy hp => hP.glue z b2 _ (X.𝓕.agrees_parO q₁) y hy hp
  have hran : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q₁.1), y ∉ X.B.punct → (glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO q₁) q₁.1 y).2 ∈ range X.L.emb := fun y hy hp => by
    rw [hv y hy hp]
    by_cases hd : ∃ w : FreePunct X.B, y ∈ X.𝓕.𝔅.disc w.1
    · obtain ⟨⟨w, hw⟩, ζ, hζ, rfl⟩ := hd
      rw [mem_closedBall_zero_iff] at hζ
      rw [chart_free hw] at hp ⊢
      have hζ0 : ζ ≠ 0 := by
        rintro rfl
        rw [free_symm_zero] at hp
        exact hp (mem_punct_of_free hw)
      have hO : vpar z w.1 ∈ OΛ w.1 := (hW₀ w.1).2 (hP.mem z b2 w.1)
      obtain ⟨v, -, h2⟩ := (b4 hz).2 w hw
      have h3 := h2 ((Γf w.1 w.2).G (vpar z w.1, ζ)) ((Γf w.1 w.2).ne_zero _ hO _ hζ0) ((Γf w.1 w.2).norm_le_one hO hζ)
      rw [(hΓ w.1 w.2 _ hO ζ).2] at h3
      exact h3 ▸ mem_range_self _
    · push Not at hd
      rw [(b4 hz).1 y (hdom ▸ hy) hp hd]
      exact mem_range_self _
  have hq' : X.retr q₁ ∈ X.O := X.retr.apply_mem_retract hU₁
  have hnear := hεU (hb2 _ hU₁ b1.1)
  have hglue : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q₁.1), y ∉ X.B.punct → repVal X.𝓕.𝔅 X.L X.β (X.retr q₁).1 y = repVal X.𝓕.𝔅 X.L X.β q₁.1 y := fun y hy hp => by
    have h1 := glueAt_retr hU₁ hsat (X.𝓕.agrees_parO q₁) (by rw [hlev]; exact hran) (y := y) (by rw [hlev]; exact hy) hp
    rw [hlev] at h1
    have h2 : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (X.retr q₁).1) := by rw [gluePar_congr_a (q := q₁) (q' := X.retr q₁) (retr_a q₁)]; exact hy
    exact ((glueAt_eq_repVal _ _ h2).symm.trans h1).trans (glueAt_eq_repVal _ _ hy)
  have hdom' : gluePar (X.retr q₁).1 = gluePar q₁.1 := gluePar_congr_a (retr_a q₁)
  refine ⟨X.retr q₁, hq', hnear.1, (retr_r q₁).trans e1, (retr_a q₁).trans e2, (retr_snd q₁).trans e3, fun y hy => ?_, fun y hy hp => ?_⟩
  · have hy' : y ∈ K ∪ ctrPts X := Or.inl hy
    obtain ⟨g1, g2⟩ := hnear.2 y hy'
    obtain ⟨g3, g4⟩ := b1.2 y hy'
    rw [hsh, tShift_zero] at g2 g4
    rw [← g2, hglue y g3 fun h => hK₁.2 y hy' (Or.inl h), g4]
    exact hu hy'
  · rw [hdom'] at hy
    rw [← repVal_eq_mval hq' (by rw [hdom']; exact hy) hp, hglue y hy hp, ← glueAt_eq_repVal _ (X.𝓕.agrees_parO q₁) hy]
    exact hv y hy hp

end SFT.Perturbation
