import SFT.Orientation.NeckChartStack
import SFT.Orientation.CentreEmbeddingChange
import SFT.Orientation.BreakFormValues
import SFT.Orientation.JoinDeco

/-!
# The markers at the free ends of a glued surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §8.2 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and 1.9.

A chart `X'` is centred at a building with two floors, and `p₀'` is a point of the chart at which all pairs are glued. A decoration of the building at the centre has an image at `p₀'`: the order of the free punctures is the same, and the markers are mapped by the derivative of the projection to the glued surface, after a rotation by the change of
the phases. At the points `P(r, a, v₀)` of the family of glued maps the phases are those of the centre, so no rotation occurs. Hence coordinates at the free punctures which are adapted to a decoration of the building and coordinates which are adapted to its image on the glued surface have the same markers.

* `ChartData.ends_toPt`: the orders and the markers of the two decorations under the isomorphism of the glued surface to the centre of another chart.
* `ChartData.turn_retr_cen`: the phases at the points `P(r, a, v₀)`.
* **`GluedMaps.angle_free`**: the hypothesis on the markers of `GluedMaps.read_floors`, for the coordinates of the glued map which are pulled back from a chart centred at the glued map.
* **`exists_orbitData_deco`**: orbit data at all punctures of the building which are adapted to a decoration at the free punctures and fitted at the pairs. **`exists_orbitData_join`**: for the decoration of a joined building the integers at the pairs are determined such that the data are adapted to it at all punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm SFT.Glue

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open SFT.Orientation Building
open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame NeckSurf BuildingDisks NodedSurface SFT.Filler ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {X X' : ChartData δ}

/-! ## 1. The phases -/

namespace ChartData

/-- The retraction `P` does not change the phases at the free punctures. -/
theorem phaseAt_retr_cen (w : GlPar X) (z : FreePunct X.B) : X.phaseAt z (X.retr.toFun (cenP X w)) = X.phaseAt z X.center := by
  rw [retr_cen]
  have h1 : ∀ x : (GSp δ X.hB X.N) 0, ((ZSp.par (tauV X.hβ X.𝓕.𝔅 X.L X.hB x)).2 z).2 = ((ZSp.par x.2.2).2 z).2 := fun x => by rw [par_tauV]
  change ((ZSp.par (tauV X.hβ X.𝓕.𝔅 X.L X.hB (pushG X.𝓕.𝔅 X.R X.hB (tau X.hβ X.𝓕.𝔅 X.L X.hB (cenX X w))))).2 z).2 = _
  rw [h1]
  change ((ZSp.par (pushV X.𝓕.𝔅 X.R X.hB (tauV X.hβ X.𝓕.𝔅 X.L X.hB (cenX X w)))).2 z).2 = _
  rw [par_pushV, h1]
  rfl

/-- **No rotation occurs at the points `P(r, a, v₀)`.** -/
theorem turn_retr_cen (w : GlPar X) (x : (NodedSurface.sigma X.Y).S) : X.turn (X.retr.toFun (cenP X w)) x = 0 := by
  by_cases h : x ∈ X.B.neg ∪ X.B.pos
  · rw [show X.turn (X.retr.toFun (cenP X w)) x = X.turn (X.retr.toFun (cenP X w)) (⟨x, h⟩ : FreePunct X.B).1 from rfl, turn_eq, phaseAt_retr_cen, sub_self, mul_zero, zero_div]
  · exact dif_neg h

/-! ## 2. The decorations -/

variable [CompactSpace Q] {bp : orbits H → Q} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')}

/-- **The decorations at the centre of `X` and at the point `p₀'` of `X'`**, if they correspond to each other under `Φ₀`: the orders of the free punctures, and the markers up to positive factors. The building at the centre of `X'` may have several floors. -/
theorem ends_toPt {d : NumDeco bp (bld X.hB)} {d' : NumDeco bp (bld X'.hB)} (e : transport bp hp' d'.cls = DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ₀ (transport bp X.center_mem d.cls)) :
    d'.toDeco.ends.map (ChartData.pr p₀') = d.toDeco.ends.map (toPt Φ₀).φ.φ ∧
      ∀ x, (bld X'.hB).IsFree x → ∃ y, (toPt Φ₀).φ.φ y = ChartData.pr p₀' x ∧ ∃ s : ℝ, 0 < s ∧ prD p₀' x (X'.Srf.rotL x (X'.turn p₀' x) (d'.ray x)) = s • (toPt Φ₀).φ.D y (d.ray y) := by
  let F : DecoMap bp (bld X.hB) (X'.glued p₀' hp') := (decoMap bp X.center_mem).comp (DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ₀)
  let G : DecoMap bp (bld X'.hB) (X'.glued p₀' hp') := decoMap bp hp'
  have hF : ∀ y, F.f y = (toPt Φ₀).φ.φ y := fun y => (toPt_apply Φ₀ y).symm
  obtain ⟨d'', h1⟩ := F.exists_rel d
  have h2 : F.map d.cls = d''.cls := (DecoMap.map_mk_iff F).2 h1
  have h3 : G.Rel d' d'' := (DecoMap.map_mk_iff G).1 (e.trans ((DecoMap.map_comp (decoMap bp X.center_mem) (DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ₀) d.cls).symm.trans h2))
  refine ⟨?_, fun x hx => ?_⟩
  · change (d'.P ++ d'.N).map G.f = (d.P ++ d.N).map _
    rw [List.map_append, List.map_append, ← h3.2.1, ← h3.1, h1.2.1, h1.1]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun y _ => hF y) (List.map_congr_left fun y _ => hF y)
  · obtain ⟨y, hy, hy'⟩ := F.exists_isFree (G.isFree hx)
    obtain ⟨r, hr, k1⟩ := h1.2.2.2 y hy
    obtain ⟨r', hr', k2⟩ := h3.2.2.2 x hx
    have k4 : F.L y (d.ray y) = (toPt Φ₀).φ.D y (d.ray y) := by
      rw [D_toPt]
      have k5 : (decoMap bp X.center_mem).L y (d.ray y) = prD X.center y (d.ray y) := by
        change prD X.center y (X.Srf.rot y (X.turn X.center y) (d.ray y)) = _
        rw [show X.turn X.center y = 0 from ?_, show X.Srf.rot y 0 (d.ray y) = d.ray y by simp [NodedSurface.rot]]
        by_cases h : y ∈ X.B.neg ∪ X.B.pos
        · rw [show X.turn X.center y = X.turn X.center (⟨y, h⟩ : FreePunct X.B).1 from rfl, turn_eq, sub_self, mul_zero, zero_div]
        · exact dif_neg h
      exact congrArg (Φ₀.φ.D (ChartData.pr X.center y)) k5
    refine ⟨y, (hF y).symm.trans hy', r'⁻¹ * r, mul_pos (inv_pos.2 hr') hr, ?_⟩
    have k6 : r • (toPt Φ₀).φ.D y (d.ray y) = r' • prD p₀' x (X'.Srf.rotL x (X'.turn p₀' x) (d'.ray x)) := by
      rw [← k4]; exact k1.symm.trans ((congrArg d''.ray hy').trans k2)
    rw [mul_smul, k6, smul_smul, inv_mul_cancel₀ hr'.ne', one_smul]

end ChartData

/-! ## 3. The isomorphism of the glued surface -/

section Iso

variable [CompactSpace Q] {bp : orbits H → Q} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')}
  {S' : MapOn X'} {e : (MultiDisks.glued X'.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2).Iso X.Srf}

/-- **The decoration of the glued surface.** `e` is the isomorphism of the glued surface at `p₀'` to the centre of `X`. The order at the centre of `X` is the image of the order `d'` at the centre of `X'`, and the markers of `d` are positive multiples of the images of those of `d'`, if the phases at `p₀'` are those of the centre. -/
theorem ends_isoTo (D' : X'.CRData) (hS' : S' = chartMap hp') (hl : ∀ (x : X.Srf.S) (z : (NodedSurface.sigma X'.Y).S), e.φ (MultiDisks.proj X'.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 z) = x ↔ Φ₀.φ.φ (ChartData.pr X.center x) = ChartData.pr p₀' z)
    {d : NumDeco bp (bld X.hB)} {d' : NumDeco bp (bld X'.hB)} (hd : transport bp hp' d'.cls = DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ₀ (transport bp X.center_mem d.cls)) (ht : ∀ x, X'.turn p₀' x = 0) :
    d.toDeco.ends = d'.toDeco.ends.map (fun x => e.φ (MultiDisks.proj X'.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 x)) ∧
      ∀ x, (bld X'.hB).IsFree x → ∃ s : ℝ, 0 < s ∧ e.D (MultiDisks.proj X'.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 x) (MultiDisks.D X'.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 x (d'.ray x)) = s • d.ray (e.φ (MultiDisks.proj X'.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 x)) := by
  subst hS'
  have he : ∀ x, e.φ ((toPt Φ₀).φ.φ x) = x := fun x => by
    obtain ⟨z, -, h1, -⟩ := exists_mid_point D' Φ₀ x
    exact (congrArg e.φ h1).trans ((hl x z).2 ((toPt_apply Φ₀ x).symm.trans h1))
  obtain ⟨h1, h2⟩ := ends_toPt hd
  refine ⟨?_, fun x hx => ?_⟩
  · have h3 : (d'.toDeco.ends.map (ChartData.pr p₀')).map e.φ = (d.toDeco.ends.map (toPt Φ₀).φ.φ).map e.φ := congrArg (List.map e.φ) h1
    have h4 : (d.toDeco.ends.map (toPt Φ₀).φ.φ).map e.φ = d.toDeco.ends := (List.map_map ..).trans ((List.map_congr_left fun x _ => he x).trans (List.map_id _))
    exact h4.symm.trans (h3.symm.trans (List.map_map ..))
  · obtain ⟨y, hy, s, hs, h3⟩ := h2 x hx
    refine ⟨s, hs, ?_⟩
    rw [ht x, show X'.Srf.rotL x 0 (d'.ray x) = d'.ray x by change X'.Srf.rot x 0 (d'.ray x) = _; simp [NodedSurface.rot]] at h3
    change e.D (ChartData.pr p₀' x) (prD p₀' x (d'.ray x)) = s • d.ray (e.φ (ChartData.pr p₀' x))
    have h4 : ∀ p : (X'.glued p₀' hp').dom.S, (toPt Φ₀).φ.φ y = p → ∀ v : E2, v = s • (toPt Φ₀).φ.D y (d.ray y) → e.D p v = s • d.ray (e.φ p) := by
      rintro _ rfl _ rfl
      exact (map_smul (e.D ((toPt Φ₀).φ.φ y)) s _).trans (congrArg (s • ·) ((D_of_leftInv he y _).trans (congrArg d.ray (he y).symm)))
    exact h4 _ hy _ h3

end Iso

/-! ## 4. The markers of the glued map -/

section Angle

variable [CompactSpace Q] [IsEmpty (FloorNode X'.B)] {bp : orbits H → Q} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')}
  {𝒜' : Ambient J (emC X'.L)} {h₀ : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u} {M : ℕ} {ι : Fin M ≃ Pr X'.B} {T : ∀ j, PairFrameAt 𝒜' h₀ j}
  {hk : ∀ c, (X'.𝓕.𝔅.𝒟 c).AgreesOn (X'.Y c).j} {κ : Type} (𝒢 : GluedMaps hk κ) {t : κ}

/-- A puncture of the building which is not a point of a pair is a free puncture. -/
theorem isFree_of_ne {x : (endSystem δ X'.hB).free.Γ} (hx : ∀ j b, x ≠ pairΓ j b) : (bld X'.hB).IsFree x.1 := by
  rcases free_Γ_eq x with (h | ⟨z', h⟩) | h | ⟨z, h⟩
  · exact Or.inl h
  · exact absurd (Subtype.ext rfl) (hx (.inl ⟨(x.1, z'), h⟩) false)
  · exact Or.inr h
  · exact absurd (Subtype.ext rfl) (hx (.inl ⟨(z, x.1), h⟩) true)

/-- The points of the pairs are not free punctures. -/
theorem not_isFree_pairΓ (j : Pr X'.B) (b : Bool) {x : (NodedSurface.sigma X'.Y).S} (hx : x = (pairΓ j b).1) : ¬ (bld X'.hB).IsFree x := fun hf => by
  have h1 : x ∈ X'.B.neg ∪ X'.B.mark ∪ X'.B.pos := hf.elim Or.inr fun h => Or.inl (Or.inl h)
  refine disjoint_left.1 X'.hB.free_nodal h1 ?_
  subst hx
  rcases j with z | z
  · cases b
    exacts [z.2.mem_nodalPts.1, z.2.mem_nodalPts.2]
  · exact isEmptyElim z

/-- **The markers of a glued map.** The coordinates `𝒪` of the building at the free punctures are adapted to the markers of a decoration `d'`, and the coordinates `𝒪₁` at the centre of `X` to those of the corresponding decoration `d`. Then the coordinates of the glued map which are pulled back from `X` and the coordinates `𝒪` have the same markers. -/
theorem _root_.SFT.Orientation.GluedMaps.angle_free (D' : X'.CRData) (h1 : 𝒢.mapOn t = chartMap hp') {e : (MultiDisks.glued X'.𝓕.𝔅.𝒟 (𝒢.mapOn t).1.1.1 (𝒢.mapOn t).1.2).Iso X.Srf} {r : ℝ} (hS : (𝒢.mapOn t).IsoTo X e r)
    (hl : ∀ (x : X.Srf.S) (z : (NodedSurface.sigma X'.Y).S), e.φ (𝒢.pr t z) = x ↔ Φ₀.φ.φ (ChartData.pr X.center x) = ChartData.pr p₀' z)
    {d : NumDeco bp (bld X.hB)} {d' : NumDeco bp (bld X'.hB)} (hd : transport bp hp' d'.cls = DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ₀ (transport bp X.center_mem d.cls)) (ht : ∀ x, X'.turn p₀' x = 0)
    {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {𝒪₁ : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} (hm₁ : 𝒪₁.Marked d.ray)
    {𝒪 : OrbitData (endSystem δ X'.hB).free J X'.B.a X'.B.u} (hm : ∀ x : (endSystem δ X'.hB).free.Γ, (∀ j b, x ≠ pairΓ j b) → ∃ s : ℝ, 0 < s ∧ (NodedSurface.sigma X'.Y).dφ (𝒪.φ x) x.1 (d'.ray x.1) = s)
    {al : SurfLoc (mapBundle 𝒜' h₀.free) (mapBundle 𝒜' (𝒢.smooth t)) (mapTerm 𝒜' X'.B.a X'.B.u) (mapTerm 𝒜' (𝒢.a' t) (𝒢.u' t))} {N : NeckSurf (V := fun _ => SumV (GWMemoir.StdE (n - 1))) al (nbF ι T) (fun _ => sumCS (stdCS (n - 1))) (𝒢.R ι t)}
    (hτ : ∀ y, al.τ.symm y = 𝒢.pr t y) (i : (𝒢.W' t).Γ) : Angle (al.τ.trans (𝒪.φ (N.allEnds.f i))) ((hS.pull 𝒜' (𝒢.smooth t) h 𝒪₁).φ i) 0 := by
  set x := N.allEnds.f i with hx
  have hx1 : ∀ j b, x ≠ pairΓ j b := fun j b hh => by
    obtain ⟨k, rfl⟩ := ι.surjective j
    refine N.allEnds_ne i (!b) k ?_
    rw [nbF_x, ← hx, hh, nbΓ, Bool.not_not]
  have hi := N.allEnds.mem i
  have hxi : al.τ i.1 = x.1 := N.allEnds.eq i
  have hpi : 𝒢.pr t x.1 = i.1 := by rw [← hτ, ← hxi, al.τ.left_inv hi]
  obtain ⟨s, hs, e1⟩ := hm x hx1
  obtain ⟨-, h2⟩ := ends_isoTo D' h1 hl hd ht
  obtain ⟨s', hs', e2⟩ := h2 x.1 (isFree_of_ne hx1)
  let v : E2 := MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar (𝒢.x t)) hk x.1 (d'.ray x.1)
  -- the derivative of the projection is the inverse of the one of `τ`
  have hτ' : (al.τ.symm : (NodedSurface.sigma X'.Y).S → _) = 𝒢.pr t := funext hτ
  have h3 : ∀ w : E2, MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar (𝒢.x t)) hk x.1 (al.D i.1 w) = w := fun w => by
    have := al.symm_D hi w
    rw [hxi, hτ'] at this
    exact this
  have h4 : al.D i.1 v = d'.ray x.1 := by
    have h5 : (al.D i.1 : E2 →ₗ[ℝ] E2) ∘ₗ (MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar (𝒢.x t)) hk x.1 : E2 →ₗ[ℝ] E2) = LinearMap.id := (LinearMap.comp_eq_id_comm ℝ E2).1 (LinearMap.ext h3)
    exact LinearMap.congr_fun h5 (d'.ray x.1)
  have hφ : (NodedSurface.sigma X'.Y).IsHolChart (𝒪.φ x) x.1 := (𝒪.end_ x).end_.hol
  have k1 : (MultiDisks.glued X'.𝓕.𝔅.𝒟 (gluePar (𝒢.x t)) hk).dφ (al.τ.trans (𝒪.φ x)) i.1 v = s := by
    have h6 := (al.hasD_chart hφ hi (by rw [hxi]; exact hφ.1)).mfderiv
    refine (congrArg (fun A : E2 →L[ℝ] ℂ => A v) h6).trans ?_
    change (NodedSurface.sigma X'.Y).dφ (𝒪.φ x) (al.τ i.1) (al.D i.1 v) = s
    rw [h4, hxi]; exact e1
  have h7 : e.D i.1 v = s' • d.ray (e.φ i.1) := by
    have h8 : ∀ p, 𝒢.pr t x.1 = p → e.D p v = s' • d.ray (e.φ p) := by rintro _ rfl; exact e2
    exact h8 _ hpi
  let y : (endSystem δ X.hB).Γ := (along_map hS.compat 𝒜' (IsLocallyConstant.const r) hS.a_eq hS.u_eq (𝒢.smooth t) h).pt i
  have hy : y.1 = e.φ i.1 := rfl
  obtain ⟨s₁, hs₁, e3⟩ := hm₁ y
  have hφ₁ : X.Srf.IsHolChart (𝒪₁.φ y) (e.φ i.1) := (𝒪₁.end_ y).end_.hol
  have k2 : (MultiDisks.glued X'.𝓕.𝔅.𝒟 (gluePar (𝒢.x t)) hk).dφ ((hS.pull 𝒜' (𝒢.smooth t) h 𝒪₁).φ i) i.1 v = (s' * s₁ : ℝ) := by
    refine (NodedSurface.Iso.dφ_chart e hφ₁ v).trans ?_
    rw [h7, map_smul, Complex.real_smul, Complex.ofReal_mul]
    exact congrArg _ e3
  have h9 := (al.isHolChart hφ hi hxi).dφ_change ((hS.pull 𝒜' (𝒢.smooth t) h 𝒪₁).end_ i).end_.hol v
  rw [k1, k2] at h9
  have hpos := mul_pos hs' hs₁
  refine ⟨s / (s' * s₁), div_pos hs hpos, ?_⟩
  rw [Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hpos.ne')]
  exact h9.symm

end Angle

/-! ## 5. The coordinates of the building -/

section Data

variable [CompactSpace Q] [IsEmpty (FloorNode X.B)] {bp : orbits H → Q} {m k : ℕ} {𝔉 : OrbitFrames (δ.δ m) k}

/-- Orbit data over `𝔉` for a building of all classes, with the orbits of the building. -/
theorem exists_orbitData_frames (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (𝔉 : OrbitFrames (δ.δ m) k) : ∃ 𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u, 𝒪.Uses 𝔉 m ∧ ∀ x, X.B.orbit x.1 = some (𝒪.at_ x) := by
  choose γ hγ hγ' using fun P => 𝔉.isFor P
  obtain ⟨𝒪₀, h𝒪₀⟩ := Building.exists_hasTriv (β := bld X.hB) hB (γ := γ) (ψ := 𝔉.ψ) fun P => ⟨hγ P, hγ' P⟩
  have hat : ∀ y : (endSystem δ X.hB).Γ, X.B.orbit y.1 = some (OrbitData.at_ (W := endSystem δ X.hB) 𝒪₀ y) := fun y => by
    obtain ⟨P, hP⟩ := X.hB.exists_orbit y.2
    rw [hP]; exact congrArg some (Subtype.ext (h𝒪₀ y P hP).1.symm)
  obtain ⟨𝒪, hU, hP, -⟩ := OrbitData.exists_uses (W := endSystem δ X.hB) (m := m) (𝒪 := 𝒪₀) 𝔉 fun y => (congrArg (δ.δ m).δ (hat y)).symm
  exact ⟨𝒪, hU, fun x => (hat x).trans (congrArg some (Subtype.ext (congrFun hP x).symm))⟩

/-- **Orbit data at all punctures of the building, adapted to a decoration.** At the free punctures the markers of the decoration are positive real in the coordinates, and at the pairs the coordinates are the fitted ones, for any choice of the integers at the pairs. -/
theorem exists_orbitData_deco (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hb : 𝔉.IsBased bp) {μ : Marking X} (hμ : μ.IsOf 𝔉) (d : Deco bp (bld X.hB)) :
    ∃ 𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u, 𝒪.Uses 𝔉 m ∧ IsPairData μ 𝒪 ∧ ∀ x : (endSystem δ X.hB).free.Γ, (∀ j b, x ≠ pairΓ j b) → ∃ s : ℝ, 0 < s ∧ (NodedSurface.sigma X.Y).dφ (𝒪.φ x) x.1 (d.ray x.1) = s := by
  classical
  obtain ⟨𝒪₀, hU₀, hat⟩ := exists_orbitData_frames hB 𝔉
  -- at the pairs any ray with the limit in the base point may be taken
  have key : ∀ x : (NodedSurface.sigma X.Y).S, ∃ v : E2, v ≠ 0 ∧ ((bld X.hB).IsFree x → v = d.ray x) ∧ ∀ hx : x ∈ (endSystem δ X.hB).Γ, (NodedSurface.sigma X.Y).IsDirLimit X.B.u x v (bp (𝒪₀.at_ ⟨x, hx⟩)) := fun x => by
    by_cases hf : (bld X.hB).IsFree x
    · exact ⟨d.ray x, d.ray_ne x, fun _ => rfl, fun hx => d.lim x hf _ (hat ⟨x, hx⟩)⟩
    by_cases hx : x ∈ (endSystem δ X.hB).Γ
    · let y : (endSystem δ X.hB).Γ := ⟨x, hx⟩
      have hh := (𝒪₀.end_ y)
      obtain ⟨v, hv⟩ := hh.end_.hol.dφ_surjective 1
      have hv0 : v ≠ 0 := by rintro rfl; rw [map_zero] at hv; exact zero_ne_one hv
      have h1 : (NodedSurface.sigma X.Y).EndRep 3 ((endSystem δ X.hB).w 0 y.1) (𝒪₀.ε y) (𝒪₀.P y) X.B.a X.B.u (𝒪₀.φ y) (𝒪₀.c y) (𝒪₀.γ y) := ⟨hh.end_.a_cls 3 0, fun f hf => hh.end_.u_cls f hf 3 0⟩
      refine ⟨v, hv0, fun h => absurd h hf, fun _ => (h1.isDirLimit_iff hh.sign le_rfl ((endSystem δ X.hB).lt 0 y.1) hh.end_.hol (r := 1) (θ := 0) one_pos ?_).2 ?_⟩
      · rw [hv]; simp
      · rw [mul_zero, AddCircle.coe_zero, ← hb, ← hU₀.ψ_eq y, 𝒪₀.hψ]
    · exact ⟨d.ray x, d.ray_ne x, fun _ => rfl, fun h => absurd h hx⟩
  choose ray h0 h1 h2 using key
  obtain ⟨𝒪₁, hU, hP, -, hm⟩ := 𝒪₀.exists_marked (m := m) (𝔉 := 𝔉) hb hU₀.w_eq h0 fun x => h2 x.1 x.2
  obtain ⟨𝒪, hU', hp, h3⟩ := exists_orbitData_pairs hB hμ hU
  refine ⟨𝒪, hU', hp, fun x hx => ?_⟩
  obtain ⟨s, hs, e⟩ := hm ⟨x.1, free_Γ_eq x⟩
  refine ⟨s, hs, ?_⟩
  rw [(h3 x hx).1, ← h1 x.1 (isFree_of_ne hx)]
  exact e

/-- **Orbit data adapted to the decoration of a joined building.** `e` belongs to the decorations `d`, `d'` of the two parts, and the parametrizations of the orbits in the chart begin at the base points of `𝔉`. Then the integers at the pairs are determined such that the markers of `e` are positive real in the fitted coordinates at all punctures. -/
theorem exists_orbitData_join {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {Mb : PMatching v u} (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hX : IsBasedAt X 𝔉) (hb : 𝔉.IsBased bp)
    {f : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu Mb) (bld X.hB)} {d : Deco bp v} {d' : Deco bp u} {e : Deco bp (bld X.hB)} (he : IsJoinDeco f d d' e) :
    ∃ (μ : Marking X) (𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u), μ.IsOf 𝔉 ∧ 𝒪.Uses 𝔉 m ∧ IsPairData μ 𝒪 ∧ 𝒪.Marked e.ray := by
  obtain ⟨jj, hjj⟩ := he.exists_int hB (fun _ => 0) fun z P hP => by rw [AddCircle.coe_zero, hX _ P hP]; exact hb P
  obtain ⟨μ, hj, hμ⟩ := exists_marking_frames hX jj
  obtain ⟨𝒪, hU, hp, hm⟩ := exists_orbitData_deco hB hb hμ e
  refine ⟨μ, 𝒪, hμ, hU, hp, fun x => ?_⟩
  by_cases hx : ∀ j b, x ≠ pairΓ j b
  · exact hm x hx
  push Not at hx
  obtain ⟨z | z, b, rfl⟩ := hx
  · obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
    obtain ⟨⟨a1, -⟩, a2, -⟩ := hp z P hP
    obtain ⟨b1, b2⟩ := hjj z P hP
    simp only [sub_zero, ← hj] at b1 b2
    cases b
    · rw [a1]; exact b1
    · rw [a2]; exact b2
  · exact isEmptyElim z

end Data

/-! ## 6. A chart centred at a glued map -/

section Centre

open Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x₀ y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy)
  {T : ChartTriv a x₀} {hyT : y ∈ T.V} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)}

/-- **The decoration of `S` and the decoration `e₀` at the centre of the chart `T`**, if the decoration of `S` is the image of `e₀` under the transport in the chart. -/
theorem CentreSetup.transport_of_isIdOf (hΦ : S.IsIdOf hyT Φ₀) {e₀ : NumDeco bp (bld T.i.X.hB)} (hd : S.deco = (ModelDeco.inTriv T hyT).symm (transport bp (T.pt y).2 e₀.cls)) :
    transport bp (T.pt y).2 e₀.cls = DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ₀ (transport bp S.T.i.X.center_mem S.d.cls) := by
  have h1 : ModelDeco.inTriv T hyT S.deco = transport bp (T.pt y).2 e₀.cls := by rw [hd, Equiv.apply_symm_apply]
  have h3 := ModelDeco.inTriv_act (bp := bp) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) S.T T S.T.mem hyT S.deco
  have h4 : ModelDeco.inTriv S.T S.T.mem S.deco = transport bp (S.T.pt y).2 S.d.cls := Equiv.apply_symm_apply _ _
  rw [ModelDeco.act_unit, h1, h4] at h3
  exact deco_point hΦ h3

variable [IsEmpty (FloorNode T.i.X.B)] {𝒜' : Ambient J (emC T.i.X.L)} {h₀ : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {M : ℕ} {ι : Fin M ≃ Pr T.i.X.B} {F : ∀ j, PairFrameAt 𝒜' h₀ j}
  {hk : ∀ c, (T.i.X.𝓕.𝔅.𝒟 c).AgreesOn (T.i.X.Y c).j} {κ : Type} {𝒢 : GluedMaps hk κ} {t : κ}

/-- **The markers and the order at the free ends of a glued map.** The object `y` lies in the chart `T` at the point `P(r, a, v₀)` of the family of glued maps, `S` is a choice in a chart centred at `y` whose decoration is the image of the decoration `e₀` at the centre of `T`, and the coordinates `𝒪` of the building are adapted to `e₀` at the free punctures. Then `𝒪` and
the coordinates of `S`, pulled back to the glued surface, have the same markers, and the order of `S`, pulled back to the glued surface, is the order of `e₀`. -/
theorem CentreSetup.angle_glued (hΦ : S.IsIdOf hyT Φ₀) {e₀ : NumDeco bp (bld T.i.X.hB)} (hd : S.deco = (ModelDeco.inTriv T hyT).symm (transport bp (T.pt y).2 e₀.cls))
    (h1 : 𝒢.mapOn t = chartMap (T.pt y).2) {w : GlPar T.i.X} (hw : (T.pt y).1 = T.i.X.retr.toFun (cenP T.i.X w)) {e : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 (𝒢.mapOn t).1.1.1 (𝒢.mapOn t).1.2).Iso S.T.i.X.Srf} {r : ℝ} (hS : (𝒢.mapOn t).IsoTo S.T.i.X e r)
    (hl : ∀ (x : S.T.i.X.Srf.S) (z : (NodedSurface.sigma T.i.X.Y).S), e.φ (𝒢.pr t z) = x ↔ Φ₀.φ.φ (ChartData.pr S.T.i.X.center x) = ChartData.pr (T.pt y).1 z)
    {𝒪 : OrbitData (endSystem δ T.i.X.hB).free J T.i.X.B.a T.i.X.B.u} (hm : ∀ x : (endSystem δ T.i.X.hB).free.Γ, (∀ j b, x ≠ pairΓ j b) → ∃ s : ℝ, 0 < s ∧ (NodedSurface.sigma T.i.X.Y).dφ (𝒪.φ x) x.1 (e₀.ray x.1) = s)
    {al : SurfLoc (mapBundle 𝒜' h₀.free) (mapBundle 𝒜' (𝒢.smooth t)) (mapTerm 𝒜' T.i.X.B.a T.i.X.B.u) (mapTerm 𝒜' (𝒢.a' t) (𝒢.u' t))} {N : NeckSurf (V := fun _ => SumV (GWMemoir.StdE (n - 1))) al (nbF ι F) (fun _ => sumCS (stdCS (n - 1))) (𝒢.R ι t)}
    (hτ : ∀ y, al.τ.symm y = 𝒢.pr t y) :
    (∀ i, Angle (al.τ.trans (𝒪.φ (N.allEnds.f i))) ((hS.pull 𝒜' (𝒢.smooth t) S.h S.𝒪).φ i) 0) ∧
      ∃ l : List (𝒢.W' t).Γ, l.Nodup ∧ (∀ i, i ∈ l) ∧ S.l.map Subtype.val = l.map (fun i => e.φ i.1) ∧ l.map (fun i => (N.allEnds.f i).1) = e₀.toDeco.ends := by
  have hc := S.transport_of_isIdOf hΦ hd
  have ht : ∀ x, T.i.X.turn (T.pt y).1 x = 0 := fun x => by rw [hw]; exact turn_retr_cen w x
  refine ⟨fun i => 𝒢.angle_free T.i.D h1 hS hl hc ht S.marked hm hτ i, ?_⟩
  -- the punctures of the glued surface are the punctures of the centre of `S.T`
  have hΓ : ∀ z, z ∈ (𝒢.W' t).Γ ↔ e.φ z ∈ (endSystem δ S.T.i.X.hB).Γ := hS.compat.Γ
  let g : (endSystem δ S.T.i.X.hB).Γ → (𝒢.W' t).Γ := fun x => ⟨e.φ.symm x.1, (hΓ _).2 (by rw [show e.φ (e.φ.symm x.1) = x.1 from e.φ.apply_symm_apply _]; exact x.2)⟩
  have hg : ∀ x, e.φ (g x).1 = x.1 := fun x => e.φ.apply_symm_apply _
  have hgi : Injective g := fun x x' h => Subtype.ext ((hg x).symm.trans ((congrArg (fun z : (𝒢.W' t).Γ => e.φ z.1) h).trans (hg x')))
  have h2 : S.l.map Subtype.val = (S.l.map g).map (fun i => e.φ i.1) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => (hg x).symm
  refine ⟨S.l.map g, S.nodup.map hgi, fun i => ?_, h2, ?_⟩
  · refine List.mem_map.2 ⟨⟨e.φ i.1, (hΓ _).1 i.2⟩, S.all _, Subtype.ext ?_⟩
    exact e.φ.symm_apply_apply _
  · obtain ⟨h3, -⟩ := ends_isoTo T.i.D h1 hl hc ht
    have h4 : (S.l.map g).map (fun i => e.φ i.1) = e₀.toDeco.ends.map (fun x => e.φ (𝒢.pr t x)) := h2.symm.trans (S.order.trans h3)
    have h5 : (S.l.map g).map (fun i => i.1) = e₀.toDeco.ends.map (𝒢.pr t) := by
      refine List.map_injective_iff.2 e.φ.injective ?_
      exact (List.map_map ..).trans (h4.trans (List.map_map ..).symm)
    have h6 : (S.l.map g).map (fun i => al.τ i.1) = e₀.toDeco.ends.map (fun x => al.τ (𝒢.pr t x)) := (List.map_map (g := al.τ) (f := fun i : (𝒢.W' t).Γ => i.1)).symm.trans ((congrArg (List.map al.τ) h5).trans (List.map_map ..))
    refine (List.map_congr_left fun i _ => (N.allEnds.eq i).symm).trans (h6.trans ?_)
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
    change al.τ (𝒢.pr t x) = x
    rw [← hτ]
    refine al.τ.right_inv ?_
    have hf : (bld T.i.X.hB).IsFree x := (List.mem_append.1 hx).imp (e₀.memP x).1 (e₀.memN x).1
    have hx' : x ∈ (endSystem δ T.i.X.hB).free.Γ := Or.inl (hf.imp Or.inl Or.inl)
    rcases N.allEnds_or ⟨x, hx'⟩ with ⟨i, hi⟩ | ⟨b, j, hj⟩
    · have h7 : al.τ i.1 = x := (N.allEnds.eq i).trans (congrArg Subtype.val hi)
      exact h7 ▸ al.τ.map_source (N.allEnds.mem i)
    · exact absurd hf (not_isFree_pairΓ (ι j) (!b) (hj.symm.trans (nbF_x ι F b j)))

/-- **The choices at a glued map exist.** `y` is a smooth object over the point of a member of the family, with one floor and no nodes. For each decoration `e₀` at the centre of the chart there are a choice `S` in a chart centred at `y` with the image of `e₀`, and the isomorphisms `Φ₀`, `e` of `angle_glued`. -/
theorem exists_centreSetup_glued (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hy : y ∈ a.S.A.X.PObj.smoothSet) (hyT : y ∈ T.V) (hp : ((modelTriv a y).bld y).IsSmoothFloor) (h1 : 𝒢.mapOn t = chartMap (T.pt y).2) (e₀ : NumDeco bp (bld T.i.X.hB)) :
    ∃ (S : CentreSetup a 𝔉 bp hy) (Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)) (_ : S.IsIdOf hyT Φ₀) (_ : S.deco = (ModelDeco.inTriv T hyT).symm (transport bp (T.pt y).2 e₀.cls))
      (e : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 (𝒢.mapOn t).1.1.1 (𝒢.mapOn t).1.2).Iso S.T.i.X.Srf) (r : ℝ) (_ : (𝒢.mapOn t).IsoTo S.T.i.X e r), ∀ (x : S.T.i.X.Srf.S) (z : (NodedSurface.sigma T.i.X.Y).S), e.φ (𝒢.pr t z) = x ↔ Φ₀.φ.φ (ChartData.pr S.T.i.X.center x) = ChartData.pr (T.pt y).1 z := by
  obtain ⟨S, hd⟩ := CentreSetup.exists_setup (hx := hy) hn hb hp ((ModelDeco.inTriv T hyT).symm (transport bp (T.pt y).2 e₀.cls))
  obtain ⟨Φ₀, hΦ⟩ := S.exists_isIdOf hyT
  obtain ⟨e, r, hS, hl⟩ := 𝒢.exists_isoTo h1 Φ₀ S.top_eq
  exact ⟨S, Φ₀, hΦ, hd, e, r, hS, hl⟩

end Centre

end SFT
