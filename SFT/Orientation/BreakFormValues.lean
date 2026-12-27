import SFT.Orientation.BreakCorr
import SFT.Orientation.PointRead
import SFT.Orientation.FaceRead
import SFT.Orientation.CentreEmbedding

/-!
# The values of the map of the forms at a point near a building with several floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15, §18.3–18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248), §3.4.

`X` is a chart centred at `y`, `X'` a chart near a building with several floors, `p₀'` the point of `X'` over `y` and `Φ₀` the isomorphism of the buildings. A vector of the fibre over `y` is given in `X'` by a form `ξ'` on the pieces of `X'` and in `X` by a form along the map of `y`. Both are the same form `ω` on the building, read in the embeddings of the two charts.

* **`exists_value_point`**: the values of the two readings at points `x` and `z` with `Φ₀ [x] = [z]`.
* **`CentreSetup.exists_value_brkG`**: so for the isomorphism `g = brkG β` of the targets of the two readings of the linearized operator at `y`.
* **`CentreSetup.eq_brkG`**: the isomorphism `𝔤` of the forms on the glued surface with the forms at `y`, which is defined by its values, takes the glued form of `ζ` to `g ζ`. `CentreSetup.glued_of_eq_brkG`: the converse.
* `ChartTriv.brkForm_face`: in the reading by the filled section `β⁻¹ ζ` is `B(p₀') ζ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The readings of one form in two charts -/

section Value

variable {X X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')}

/-- The values of the forms along a map are `(r, TΦ v)`. -/
theorem exists_tv_ev {Y : NodedSurface} {W : EndSystem Y} {N : ℕ} {Φ : Q → Fin N → ℝ} (𝒜 : Ambient J Φ) {a : Y.S → ℝ} {u : Y.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) (ξ : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) {z : Y.S} (hz : z ∉ W.pts) (w : E2) :
    ∃ (r : ℝ) (v : E), (mapBundle 𝒜 h).ev le_rfl 0 z ξ w = (r, tanMap E Φ (u z) v) :=
  𝒜.exists_tv_of (((mapBundle 𝒜 h).ev_mem_forms ξ).1.proj hz w)

/-- `(r, v) ↦ (r, TΦ v)` is injective. -/
theorem tv_inj {X : ChartData δ} (D : X.CRData) (𝒜 : Ambient J (emC X.L)) {q : Q} {r r' : ℝ} {v v' : E} (h : ((r, tanMap E (emC X.L) q v) : ℝ × (Fin X.N → ℝ)) = (r', tanMap E (emC X.L) q v')) : r = r' ∧ v = v' := by
  have h1 := fun τ : ℝ × E => crdL_embC (D.proper.contMDiff.mdifferentiable (by simp)) 𝒜 q τ
  have h2 : embC X.L.emb J.Jtilde q (r, v) = embC X.L.emb J.Jtilde q (r', v') := (crdL X.N).injective ((h1 (r, v)).trans ((congrArg (upC 𝒜.aP 𝒜.aK (emC X.L q)) h).trans (h1 (r', v')).symm))
  exact Prod.mk.inj (embC_injective D.proper J.Jtilde q h2)

private theorem val_congr {S F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (W : S → E2 →L[ℝ] F) {s x : S} {q v : E2} {c : F} (h : W s q = c) (h1 : s = x) (h2 : q = v) : W x v = c := by
  subst h1 h2; exact h

/-- Every point of the surface of `X` corresponds to a point `z` of the pieces of `X'` with `s < R/2 + 1` in the necks, and every tangent vector to a tangent vector at `z`. -/
theorem exists_mid_point (D' : X'.CRData) (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')) (x : X.Srf.S) : ∃ z ∈ (X'.𝓕.𝔅.necks X'.hB).mid (hatPar p₀'.1), (toPt Φ₀).φ.φ x = ChartData.pr p₀' z ∧
    ∀ w₁, ∃ w₂, (toPt Φ₀).φ.D x w₁ = MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) (X'.𝓕.agrees_parO p₀') z w₂ := by
  obtain ⟨(z : X'.Srf.S), hz, e⟩ := ((neckGluing_building X'.𝓕.𝔅 X'.L X'.hB (X'.𝓕.agrees_parO p₀') (mem_hatDom hp') (D'.good p₀' hp').free (isBuilding hp')).cover_mid (hatPar_mem (mem_hatDom hp'))).surj ((toPt Φ₀).φ.φ x)
  exact ⟨z, hz, e.symm, fun w₁ => ((MultiDisks.D_bijective (X'.𝓕.agrees_parO p₀') (mid_subset_dom hp' hz)).2 _).imp fun _ h => h.symm⟩

/-- If `x` is not a puncture, `z` and `[z]` are not, and the map of the building at `p₀'` has at `[z]` the value of the map of `X` at `x`. -/
theorem notMem_of_mid (D' : X'.CRData) {x : X.Srf.S} (hx : x ∉ (endSystem δ X.hB).pts) {z : X'.Srf.S} (hz : z ∈ (X'.𝓕.𝔅.necks X'.hB).mid (hatPar p₀'.1)) (hxz : (toPt Φ₀).φ.φ x = ChartData.pr p₀' z) :
    z ∉ (endSystem δ X'.hB).pts ∧ ChartData.pr p₀' z ∉ ((X'.glued p₀' hp').ends δ).pts ∧ (X'.glued p₀' hp').data.u (ChartData.pr p₀' z) = X.B.u x := by
  have h1 : ChartData.pr p₀' z ∉ ((X'.glued p₀' hp').ends δ).pts := by
    rw [← hxz]; exact fun h3 => hx (((compatOn_building (toPt Φ₀)).pts x).2 h3)
  refine ⟨fun h3 => h1 ?_, h1, ?_⟩
  · exact ((neckGluing_building X'.𝓕.𝔅 X'.L X'.hB (X'.𝓕.agrees_parO p₀') (mem_hatDom hp') (D'.good p₀' hp').free (isBuilding hp')).pts z (Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom hp')) hz)).2 h3
  · rw [← hxz]; exact (toPt Φ₀).comm_u x fun h3 => hx ((mem_pts_iff X.hB).2 (Or.inl h3))

/-- An inverse of `toPt Φ₀` on the points is an inverse on the tangent vectors. -/
theorem D_of_leftInv {e : (X'.glued p₀' hp').dom.Iso X.Srf} (he : ∀ x, e.φ ((toPt Φ₀).φ.φ x) = x) (x : X.Srf.S) (v : E2) : e.D ((toPt Φ₀).φ.φ x) ((toPt Φ₀).φ.D x v) = v := by
  have h1 : (toPt Φ₀).φ.trans e = NodedSurface.Iso.refl _ := NodedSurface.Iso.ext he
  have h3 := NodedSurface.Iso.D_trans (toPt Φ₀).φ e x
  rw [h1] at h3
  exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) h3).symm.trans (congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.Iso.D_refl x))

variable [CompactSpace Q] [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)]
  {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-- **The values of one form in two charts.** `k` is a vector of the fibre at the centre of `X` and `k'` the vector of the fibre at `p₀'` with the same form on the building. If `Φ₀ [x] = [z]`, and `w₁`, `w₂` are corresponding tangent vectors, there is one `τ = (r, v) ∈ ℝ × T Q` such that the value of `A(center) k` is `(r, TΦ v)`
and the value of `k'` is the complex linear part of `(r, TΦ' v)`, where `Φ`, `Φ'` are the embeddings of the two charts. -/
theorem exists_value_point (Fc : FibreChange C) (𝒜' : Ambient J (emC X'.L)) (D : X.CRData) (D' : X'.CRData) (k : X.Fm.levelSub (D.model.fib ⟨X.center, X.center_mem⟩) 0) (k' : X'.Fm.levelSub (D'.model.fib ⟨p₀', hp'⟩) 0)
    (hk : D'.fibreEquiv₀ ⟨p₀', hp'⟩ (m := 0) (Nat.zero_le 1) k' = Φ₀.act 0 (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k))
    {x : X.Srf.S} (hx : x ∉ (endSystem δ X.hB).pts) {z : X'.Srf.S} (hz : z ∈ (X'.𝓕.𝔅.necks X'.hB).mid (hatPar p₀'.1)) (hxz : (toPt Φ₀).φ.φ x = ChartData.pr p₀' z)
    {w₁ w₂ : E2} (hw : (toPt Φ₀).φ.D x w₁ = MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) (X'.𝓕.agrees_parO p₀') z w₂) :
    ∃ (r : ℝ) (v : E), evM 𝒜 h x (Fc.A X.center k.1) w₁ = (r, tanMap E (emC X.L) (X.B.u x) v) ∧
      crdL X'.N (evF 0 z k'.1 (chP X' p₀' z w₂)) = upC 𝒜'.aP 𝒜'.aK (emC X'.L (X.B.u x)) (r, tanMap E (emC X'.L) (X.B.u x) v) := by
  have hxp : x ∉ X.B.punct := fun h1 => hx ((mem_pts_iff X.hB).2 (Or.inl h1))
  have hu : (X'.glued p₀' hp').data.u (ChartData.pr p₀' z) = X.B.u x := by rw [← hxz]; exact (toPt Φ₀).comm_u x hxp
  have h1 := Building.Iso.act_apply_φ (d := δ) (m := 0) Φ₀ (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k) (ChartData.pr X.center x) (prD X.center x w₁)
  rw [← hk, ← D_toPt, ← toPt_apply, hxz, hw] at h1
  have h2 := D'.fibreEquiv_apply ⟨p₀', hp'⟩ (m₀ := 0) (m := 0) Building.isLevel_zero (Nat.zero_le 1) k' hz w₂
  refine ⟨_, _, value_centre Fc D k hx w₁, ?_⟩
  rw [← h2, hu]
  refine (crdL_embC (D'.proper.contMDiff.mdifferentiable (by simp)) 𝒜' _ _).trans ?_
  exact congrArg (fun τ : ℝ × E => upC 𝒜'.aP 𝒜'.aK (emC X'.L (X.B.u x)) (τ.1, tanMap E (emC X'.L) (X.B.u x) τ.2)) h1

end Value

/-! ## 2. The isomorphism `g` -/

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y w : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy) {T : ChartTriv a w} {hyT : y ∈ T.V}
  {Y₁ : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] (β : ↥(T.centrePt hyT hy).K ≃L[ℝ] Y₁)

/-- The vector `β⁻¹ ζ` of the fibre over `y`, as a form on the pieces of the chart `T`. -/
def brkForm (ζ : Y₁) : T.i.X.Fm 0 := ((β.symm ζ).1 : (T.centrePt hyT hy).c.F 0)

theorem brkForm_mem (ζ : Y₁) : brkForm β ζ ∈ T.i.X.Fm.levelSub (T.i.D.model.fib (T.ψ y).down) 0 := T.mem_fib_pt hyT hy (β.symm ζ)

/-- The same vector as a form on the pieces of the chart centred at `y`. -/
def brkForm₀ (ζ : Y₁) : S.T.i.X.Fm 0 := (((T.centrePt hyT hy).transferK (S.T.centrePt S.T.mem hy) (β.symm ζ)).1 : (S.T.centrePt S.T.mem hy).c.F 0)

theorem brkG_eq (ζ : Y₁) : S.brkG β ζ = S.Fc.A S.T.i.X.center (S.brkForm₀ β ζ) := by
  have h1 : S.M.A ((KSrc S.T.i.X S.𝒜 S.h).toBase 1 S.M.cen) = S.Fc.A S.T.i.X.center :=
    (congrFun S.M_A _).trans (congrArg S.Fc.A ((congrArg (fun p => S.C.fwd (inclK p)) S.M_cen).trans ((congrArg S.C.fwd (inclK_kcen S.C)).trans S.C.fwd_cen)))
  exact (S.M.fibre_apply _).trans (DFunLike.congr_fun h1 _)

variable {S} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)}

/-- **The two forms are the same form on the building at `y`.** -/
theorem act_brkForm (hΦ : S.IsIdOf hyT Φ₀) (ζ : Y₁) :
    ∃ (n1 : S.brkForm₀ β ζ ∈ S.T.i.X.Fm.levelSub (S.T.i.D.model.fib ⟨S.T.i.X.center, S.T.i.X.center_mem⟩) 0) (n2 : brkForm β ζ ∈ T.i.X.Fm.levelSub (T.i.D.model.fib ⟨(T.pt y).1, (T.pt y).2⟩) 0),
      T.i.D.fibreEquiv₀ ⟨(T.pt y).1, (T.pt y).2⟩ (m := 0) (Nat.zero_le 1) ⟨brkForm β ζ, n2⟩ = Φ₀.act 0 (S.T.i.D.fibreEquiv₀ ⟨S.T.i.X.center, S.T.i.X.center_mem⟩ (m := 0) (Nat.zero_le 1) ⟨S.brkForm₀ β ζ, n1⟩) := by
  let p₁ := S.T.centrePt S.T.mem hy
  let p₂ := T.centrePt hyT hy
  let k : ↥p₁.K := p₂.transferK p₁ (β.symm ζ)
  have hk : p₁.transferK p₂ k = β.symm ζ := (p₂.transferK p₁).symm_apply_apply (β.symm ζ)
  have m1 : S.brkForm₀ β ζ ∈ S.T.i.X.Fm.levelSub (S.T.i.D.model.fib (S.T.ψ y).down) 0 := S.T.mem_fib_pt S.T.mem hy k
  have e2 : ((crossK a.S.A.E (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hy hy p₁ p₂ k).1 : p₂.c.F 0) = brkForm β ζ :=
    (crossK_unit a.S.A.E (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hy p₁ p₂ k).trans (congrArg (fun q : ↥p₂.K => (q.1 : p₂.c.F 0)) hk)
  have h1 := ChartTriv.crossK_eq_morIso' (T := S.T) (T' := T) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hyT hy hy k (S.brkForm₀ β ζ) m1 rfl (brkForm β ζ) (brkForm_mem β ζ) e2
  exact act_point (hX := S.T.i.full) (hX' := T.i.full) (p := S.T.ψ y) (p' := T.ψ y) (p₀' := (T.pt y).1) (hp' := (T.pt y).2) (Φ₀ := Φ₀) S.T.i.D T.i.D hΦ (ξ := S.brkForm₀ β ζ) m1 (ξ' := brkForm β ζ) (brkForm_mem β ζ) h1

/-- **The values of `g = brkG β`.** If `Φ₀ [x] = [z]`, where `Φ₀` is the identity of `y` read in the two charts, and `w₁`, `w₂` are corresponding tangent vectors, there is one `(r, v) ∈ ℝ × T Q` such that `(g ζ)(x) w₁ = (r, TΦ v)` and the value of `β⁻¹ ζ` at `z` is the complex linear part of `(r, TΦ' v)`. -/
theorem exists_value_brkG (hΦ : S.IsIdOf hyT Φ₀) (𝒜' : Ambient J (emC T.i.X.L)) (ζ : Y₁) {x : S.T.i.X.Srf.S} (hx : x ∉ (endSystem δ S.T.i.X.hB).pts) {z : T.i.X.Srf.S} (hz : z ∈ (T.i.X.𝓕.𝔅.necks T.i.X.hB).mid (hatPar (T.pt y).1.1))
    (hxz : (toPt Φ₀).φ.φ x = ChartData.pr (T.pt y).1 z) {w₁ w₂ : E2} (hw : (toPt Φ₀).φ.D x w₁ = MultiDisks.D T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y).1.1) (T.i.X.𝓕.agrees_parO (T.pt y).1) z w₂) :
    ∃ (r : ℝ) (v : E), evM S.𝒜 S.h x (S.brkG β ζ) w₁ = (r, tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u x) v) ∧
      crdL T.i.X.N (evF 0 z (brkForm β ζ) (chP T.i.X (T.pt y).1 z w₂)) = upC 𝒜'.aP 𝒜'.aK (emC T.i.X.L (S.T.i.X.B.u x)) (r, tanMap E (emC T.i.X.L) (S.T.i.X.B.u x) v) := by
  obtain ⟨n1, n2, h1⟩ := act_brkForm β hΦ ζ
  rw [brkG_eq]
  exact exists_value_point S.Fc 𝒜' S.T.i.D T.i.D ⟨_, n1⟩ ⟨_, n2⟩ h1 hx hz hxz hw

variable {S' : MapOn T.i.X} {e : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2).Iso S.T.i.X.Srf} {𝒜' : Ambient J (emC T.i.X.L)}

/-- **The comparison of `𝔤` with `g`.** `S'` is the glued surface of the point over `y` in the chart `T`, `e` its isomorphism to the surface of `y`, and `𝔤` an isomorphism of the forms with `(𝔤 ξ)(e(z)) (Te w) = g_z (ξ(z) w)`, `g_z (r, TΦ' v) = (r, TΦ v)`, see `MapOn.IsoTo.exists_embed`.
If the form `β⁻¹ ζ` on the pieces is the glued form of `ξ₀`, then `𝔤 ξ₀ = g ζ`. -/
theorem eq_brkG (hΦ : S.IsIdOf hyT Φ₀) (hS' : S' = chartMap (T.pt y).2) (hl : ∀ (x : S.T.i.X.Srf.S) (z : T.i.X.Srf.S), e.φ (MultiDisks.proj T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 z) = x ↔ Φ₀.φ.φ (ChartData.pr S.T.i.X.center x) = ChartData.pr (T.pt y).1 z)
    (h' : S'.2.1.IsSmoothCylMap J.Jtilde S'.2.2.1 S'.2.2.2) {g : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2).S → ℝ × (Fin T.i.X.N → ℝ) →L[ℝ] ℝ × (Fin S.T.i.X.N → ℝ)}
    (hg : ∀ z ∉ S'.2.1.pts, ∀ s v, g z (s, tanMap E (emC T.i.X.L) (S'.2.2.2 z) v) = (s, tanMap E (emC S.T.i.X.L) (S'.2.2.2 z) v))
    {𝔤 : ((mapBundle 𝒜' h').sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0} (h𝔤 : ∀ ξ z w, (mapBundle S.𝒜 S.h).ev le_rfl 0 (e.φ z) (𝔤 ξ) (e.D z w) = g z ((mapBundle 𝒜' h').ev le_rfl 0 z ξ w))
    {ζ : Y₁} {ξ₀ : ((mapBundle 𝒜' h').sp 2 le_rfl) 0} (hξ : ∀ z ∈ (T.i.X.𝓕.𝔅.necks T.i.X.hB).mid (hatPar (T.pt y).1.1), z ∉ (endSystem δ T.i.X.hB).pts → ∀ w,
      (crdL T.i.X.N (evF 0 z (brkForm β ζ) (chP T.i.X (T.pt y).1 z w))).1 = (mapBundle 𝒜' h').ev le_rfl 0 (MultiDisks.proj T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 z) ξ₀ (MultiDisks.D T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 z w)) :
    𝔤 ξ₀ = S.brkG β ζ := by
  subst hS'
  have he : ∀ x, e.φ ((toPt Φ₀).φ.φ x) = x := fun x => by
    obtain ⟨z, -, h1, -⟩ := exists_mid_point T.i.D Φ₀ x
    exact (congrArg e.φ h1).trans ((hl x z).2 ((toPt_apply Φ₀ x).symm.trans h1))
  refine (mapBundle S.𝒜 S.h).ev_inj fun x => ?_
  by_cases hx : x ∈ (endSystem δ S.T.i.X.hB).pts
  · exact (((mapBundle S.𝒜 S.h).ev_mem_forms (𝔤 ξ₀)).1.zero x hx).trans (((mapBundle S.𝒜 S.h).ev_mem_forms (S.brkG β ζ)).1.zero x hx).symm
  refine ContinuousLinearMap.ext fun w₁ => ?_
  -- the goal is `False` in what follows, so that the cases do not depend on the spaces of forms
  by_contra hne
  obtain ⟨z, hz, h1, h2⟩ := exists_mid_point T.i.D Φ₀ x
  obtain ⟨w₂, hw⟩ := h2 w₁
  obtain ⟨r, v, a1, a2⟩ := exists_value_brkG β hΦ 𝒜' ζ hx hz h1 hw
  obtain ⟨b1, b2, b3⟩ := notMem_of_mid T.i.D hx hz h1
  have k2 := ((hξ z hz b1 w₂).symm.trans (congrArg Prod.fst a2)).trans (𝒜'.aP_tv r v)
  have k3 := h𝔤 ξ₀ (ChartData.pr (T.pt y).1 z) (MultiDisks.D T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y).1.1) (T.i.X.𝓕.agrees_parO (T.pt y).1) z w₂)
  have k4 := D_of_leftInv (Φ₀ := Φ₀) he x w₁
  have k5 := he x
  rw [hw, h1] at k4
  rw [h1] at k5
  have k6 : g (ChartData.pr (T.pt y).1 z) (r, tanMap E (emC T.i.X.L) (S.T.i.X.B.u x) v) = (r, tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u x) v) :=
    (congrArg (fun q : Q => g (ChartData.pr (T.pt y).1 z) (r, tanMap E (emC T.i.X.L) q v) = (r, tanMap E (emC S.T.i.X.L) q v)) b3).mp (hg _ b2 r v)
  exact hne ((val_congr (fun x => (mapBundle S.𝒜 S.h).ev le_rfl 0 x (𝔤 ξ₀)) k3 k5 k4).trans ((congrArg (g _) k2).trans (k6.trans a1.symm)))

/-- **The converse**: if `𝔤 ξ₀ = g ζ`, then the form `β⁻¹ ζ` on the pieces is the glued form of `ξ₀`. In particular every `ζ` has such a form `ξ₀ = 𝔤⁻¹ (g ζ)`. -/
theorem glued_of_eq_brkG (hΦ : S.IsIdOf hyT Φ₀) (hS' : S' = chartMap (T.pt y).2) (hl : ∀ (x : S.T.i.X.Srf.S) (z : T.i.X.Srf.S), e.φ (MultiDisks.proj T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 z) = x ↔ Φ₀.φ.φ (ChartData.pr S.T.i.X.center x) = ChartData.pr (T.pt y).1 z)
    (h' : S'.2.1.IsSmoothCylMap J.Jtilde S'.2.2.1 S'.2.2.2) {g : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2).S → ℝ × (Fin T.i.X.N → ℝ) →L[ℝ] ℝ × (Fin S.T.i.X.N → ℝ)}
    (hg : ∀ z ∉ S'.2.1.pts, ∀ s v, g z (s, tanMap E (emC T.i.X.L) (S'.2.2.2 z) v) = (s, tanMap E (emC S.T.i.X.L) (S'.2.2.2 z) v))
    {𝔤 : ((mapBundle 𝒜' h').sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0} (h𝔤 : ∀ ξ z w, (mapBundle S.𝒜 S.h).ev le_rfl 0 (e.φ z) (𝔤 ξ) (e.D z w) = g z ((mapBundle 𝒜' h').ev le_rfl 0 z ξ w))
    {ζ : Y₁} {ξ₀ : ((mapBundle 𝒜' h').sp 2 le_rfl) 0} (hξ : 𝔤 ξ₀ = S.brkG β ζ) {z : T.i.X.Srf.S} (hz : z ∈ (T.i.X.𝓕.𝔅.necks T.i.X.hB).mid (hatPar (T.pt y).1.1)) (hz' : z ∉ (endSystem δ T.i.X.hB).pts) (w : E2) :
    (crdL T.i.X.N (evF 0 z (brkForm β ζ) (chP T.i.X (T.pt y).1 z w))).1 = (mapBundle 𝒜' h').ev le_rfl 0 (MultiDisks.proj T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 z) ξ₀ (MultiDisks.D T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 z w) := by
  subst hS'
  by_contra hne
  have he : ∀ x, e.φ ((toPt Φ₀).φ.φ x) = x := fun x => by
    obtain ⟨z, -, h1, -⟩ := exists_mid_point T.i.D Φ₀ x
    exact (congrArg e.φ h1).trans ((hl x z).2 ((toPt_apply Φ₀ x).symm.trans h1))
  obtain ⟨x, h1⟩ : ∃ x, (toPt Φ₀).φ.φ x = ChartData.pr (T.pt y).1 z := (toPt Φ₀).φ.φ.surjective _
  obtain ⟨w₁, hw⟩ : ∃ w₁, (toPt Φ₀).φ.D x w₁ = MultiDisks.D T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y).1.1) (T.i.X.𝓕.agrees_parO (T.pt y).1) z w :=
    (LinearMap.injective_iff_surjective (f := ((toPt Φ₀).φ.D x : E2 →ₗ[ℝ] E2))).1 ((toPt Φ₀).φ.D_injective x) _
  have hx : x ∉ (endSystem δ S.T.i.X.hB).pts := fun h3 => hz' (((neckGluing_building T.i.X.𝓕.𝔅 T.i.X.L T.i.X.hB (T.i.X.𝓕.agrees_parO (T.pt y).1) (mem_hatDom (T.pt y).2) (T.i.D.good _ (T.pt y).2).free (isBuilding (T.pt y).2)).pts z
    (Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom (T.pt y).2)) hz)).1 (by
      have h4 := ((compatOn_building (toPt Φ₀)).pts x).1 h3
      rw [h1] at h4; exact h4))
  obtain ⟨r, v, a1, a2⟩ := exists_value_brkG β hΦ 𝒜' ζ hx hz h1 hw
  obtain ⟨b1, b2, b3⟩ := notMem_of_mid T.i.D hx hz h1
  have k4 := D_of_leftInv (Φ₀ := Φ₀) he x w₁
  have k5 := he x
  rw [hw, h1] at k4
  rw [h1] at k5
  obtain ⟨r', v', c1⟩ := exists_tv_ev 𝒜' h' ξ₀ b2 (MultiDisks.D T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y).1.1) (T.i.X.𝓕.agrees_parO (T.pt y).1) z w)
  replace c1 := c1.trans (congrArg (fun q : Q => (r', tanMap E (emC T.i.X.L) q v')) b3)
  have k3 := val_congr (fun x => (mapBundle S.𝒜 S.h).ev le_rfl 0 x (𝔤 ξ₀)) (h𝔤 ξ₀ (ChartData.pr (T.pt y).1 z) (MultiDisks.D T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y).1.1) (T.i.X.𝓕.agrees_parO (T.pt y).1) z w)) k5 k4
  have k6 : g (ChartData.pr (T.pt y).1 z) (r', tanMap E (emC T.i.X.L) (S.T.i.X.B.u x) v') = (r', tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u x) v') :=
    (congrArg (fun q : Q => g (ChartData.pr (T.pt y).1 z) (r', tanMap E (emC T.i.X.L) q v') = (r', tanMap E (emC S.T.i.X.L) q v')) b3).mp (hg _ b2 r' v')
  have k7 : ((r', tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u x) v') : ℝ × (Fin S.T.i.X.N → ℝ)) = (r, tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u x) v) :=
    (k3.trans ((congrArg (g _) c1).trans k6)).symm.trans ((congrArg (fun ξ => evM S.𝒜 S.h x ξ w₁) hξ).trans a1)
  obtain ⟨rfl, rfl⟩ := tv_inj S.T.i.D S.𝒜 k7
  exact hne (((congrArg Prod.fst a2).trans (𝒜'.aP_tv r' v')).trans c1.symm)

end CentreSetup

/-! ## 3. The reading by the filled section -/

namespace ChartTriv

variable {w y : a.S.A.Obj} {T : ChartTriv a w} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)}
  (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') (hy : y ∈ T.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (hyN : (T.pt y).1 ∈ Fch.N)

/-- **In the reading by the filled section** (`ChartTriv.FaceReads`) the vector `β⁻¹ ζ` is `B(p₀) ζ`, where `p₀` is the point of the chart over `y`. -/
theorem brkForm_face {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData A) (hq : d.q = (faceData Fch hV hy hys hyN).param.dq) (ζ : rangeS d.q) :
    CentreSetup.brkForm (hy := hys) (hyT := hy) ((faceData Fch hV hy hys hyN).param.fibre.trans ((faceData Fch hV hy hys hyN).param.codEq d hq)) ζ = Fc.B (T.pt y).1 (ζ : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) := by
  have h1 : C.fwd (inclK (projK (C.inv (T.pt y).1))) = (T.pt y).1 := (Fch.g_inv _ ⟨(T.pt y).2, hyN⟩).2
  have h2 : CentreSetup.brkForm (hy := hys) (hyT := hy) ((faceData Fch hV hy hys hyN).param.fibre.trans ((faceData Fch hV hy hys hyN).param.codEq d hq)) ζ = Fc.B (C.fwd (inclK (projK (C.inv (T.pt y).1)))) (ζ : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) := rfl
  rw [h2, h1]

end ChartTriv

end SFT
