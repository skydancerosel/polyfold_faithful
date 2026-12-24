import SFT.Building.FormsAlong
import SFT.Building.BuildingTower
import SFT.Orbit.OrbitManifold

/-!
# The forms of type `(0,1)` along a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 to 11.3.

Let `α` be a building of class `(3, δ₀)`, `ũ = (a, u)`, and `Γ` the set of its punctures. The fibre over `α` consists of the `(0,1)`-forms
`e(z) : T_zS → T_{ũ(z)}(ℝ × Q)`, `J̃ e = -e j`, on `S ∖ Γ`, of class `H²_loc`, and with `e(∂_s)` of class `H^{2,δ₀}` at the nodal points and at the
punctures; the weight at a puncture is `δ₀(γ)` for the periodic orbit `γ` of `α` there, and `δ₀(∅)` at a nodal point. There are no constants and no
conditions of matching.

* `BuildingData.ends`: the points of a building with their weights.
* **`BuildingData.IsBuilding.isCylMap`**: a building is asymptotic to `J̃`-holomorphic cylinders at these points: orbit cylinders at the punctures,
  constants at the nodal points.
* **`Building.mu`**: the forms along `α` of class `(2 + m, δ_m)`; `m = 0` is the fibre.
* **`Building.Iso.act`**, `act_refl`, `act_trans`: the action `e ↦ e ∘ Tφ⁻¹` of the isomorphisms of buildings. **`Building.mu_change`**,
  `act_changeIso`: shifts of the floors, and the values at the punctures, change nothing.
* **`Building.crSection`**, `crSection_mem`, **`act_crSection`**: `½ (T ũ + J̃ T ũ j)` is of class `(2 + m, δ_m)` if `ũ` is of class `(3 + m, δ_m)`,
  and it is equivariant.
* **`Building.fibEquiv`**, **`Building.exists_fibre`**: the fibre in a fixed sc-Banach space, the forms with values in `(ℝ × V) ⊗ ℂ`.
* `Building.shiftEquiv`: change of the complex structure of the domain.
* **`exists_forms_height_two`**: an example of height two.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {X : NodedSurface}

/-! ## 1. The points with weights -/

namespace BuildingData

variable {B B' : BuildingData H X} {k m : ℕ} {δ : OrbitsStar H → ℝ} {d : WeightSequence J}

/-- **The points of a building with their weights**: `δ_m(γ_z)` at the punctures, `δ_m(∅)` at the nodal points of the nodes inside the floors. -/
def ends (B : BuildingData H X) (d : WeightSequence J) (h : B.punct.Finite) : EndSystem X where
  Γ := B.punct
  D := {p | p ∈ X.nodes ∧ ∀ x ∈ p, x ∉ B.punct}
  finite := h
  sub _ h := h.1
  disj _ h := h.2
  w m x := (d.δ m).δ (B.orbit x)
  pos _ := (d.δ 0).pos _
  mono _ := d.strictMono _
  lt m _ := (d.δ m).lt _

/-- For the disjoint unions of connected surfaces in `MapSpace.lean` this is the system used there. -/
theorem endSystem_eq_ends {ι : Type} [Fintype ι] {Y : ι → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}
    (hB : B.IsBuilding 3 (d.δ 0).δ) : endSystem d hB = B.ends d hB.finite_punct := rfl

/-- The partner of a nodal point which is not a puncture is not a puncture. -/
theorem IsBuilding.partner_notMem (hB : B.IsBuilding k δ) {x y : X.S} (h : s(x, y) ∈ X.nodes) (hx : x ∉ B.punct) : y ∉ B.punct := by
  have h1 : B.floor x = B.floor y := by
    rcases hB.floor_node x y h with h1 | h1 | h1
    · exact h1
    · exact absurd (Or.inl (Or.inr ⟨y, h1⟩)) hx
    · exact absurd (Or.inr (Or.inr ⟨y, h1⟩)) hx
  have hf : y ∉ B.neg ∪ B.mark ∪ B.pos := fun h' => Set.disjoint_left.1 hB.free_nodal h' ⟨_, h, Sym2.mem_mk_right _ _⟩
  rintro ((hy | ⟨z, hz⟩) | (hy | ⟨z, hz⟩))
  · exact hf (Or.inr hy)
  · have h2 := nodes_unique (Sym2.eq_swap ▸ h) hz.1
    subst h2; have := hz.2; omega
  · exact hf (Or.inl (Or.inl hy))
  · have h2 := nodes_unique (Sym2.eq_swap ▸ h) (Sym2.eq_swap ▸ hz.1)
    subst h2; have := hz.2; omega

/-- The points with weights are the punctures and the nodal points. -/
theorem IsBuilding.mem_pts (hB : B.IsBuilding k δ) (h : B.punct.Finite) {x : X.S} :
    x ∈ (B.ends d h).pts ↔ x ∈ B.punct ∨ x ∈ X.nodalPts := by
  constructor
  · rintro (h | ⟨p, hp, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hp.1, hx⟩
  · intro h
    by_cases hx : x ∈ B.punct
    · exact Or.inl hx
    · obtain ⟨p, hp, hxp⟩ := h.resolve_left hx
      refine Or.inr ⟨p, ⟨hp, ?_⟩, hxp⟩
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxp
      intro z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hx
      · exact hB.partner_notMem hp hx

/-- **A building of class `(k, δ_m)` is asymptotic to `J̃`-holomorphic cylinders**: at a positive or negative puncture to the orbit cylinder
`(ε T s + c, γ(ε k t))`, `ε = ±1`, and at a nodal point to a constant. -/
theorem IsBuilding.isCylMap (hB : B.IsBuilding k (d.δ m).δ) (hk : 3 ≤ k) (h : B.punct.Finite) :
    (B.ends d h).IsCylMap J.Jtilde k m B.a B.u where
  cont y hy := hB.continuousAt fun h' => hy ((hB.mem_pts h).2 (Or.inl h'))
  loc y hy := hB.regular y (fun h' => hy ((hB.mem_pts h).2 (Or.inl h'))) fun h' => hy ((hB.mem_pts h).2 (Or.inr h'))
  end_ x hx := by
    have hδ : ∀ o, 0 ≤ (d.δ m).δ o := fun o => ((d.δ m).pos o).le
    by_cases hp : x ∈ B.punct
    · obtain ⟨P, hP⟩ := hB.exists_orbit hp
      have ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt B.a y ∧ ContinuousAt B.u y := (hB.eventually_punct x).mono fun y hy => hB.continuousAt hy.1
      obtain ⟨ε, hε, hE⟩ : ∃ ε, IsEndSign ε ∧ X.HasEnd k ((d.δ m).δ (some P)) ε P.1 B.a B.u x := by
        rcases hp with hp | hp
        · exact ⟨1, Or.inl rfl, hB.end_pos x hp P hP⟩
        · exact ⟨-1, Or.inr rfl, hB.end_neg x hp P hP⟩
      obtain ⟨φ, hφ, c, γ, hγ, h1, h2⟩ := hE.exists_rep hε (hδ _) (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2)
      have hw : (B.ends d h).w m x = (d.δ m).δ (some P) := congrArg _ hP
      have hmul : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => ε * P.1.k * t :=
        ContDiff.contMDiff (contDiff_const.mul contDiff_id)
      have hq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun t : ℝ => γ.1 ((ε * P.1.k * t : ℝ) : S¹) := γ.2.smooth.comp hmul
      refine ⟨φ, hφ, ε * P.1.T, c, _, hq, fun t => by rw [hε.coe_add_one], fun t => ?_, by rw [hw]; exact h1, fun f hf => by rw [hw]; exact h2 f hf⟩
      have e1 := (P.2 γ hγ (ε * P.1.k * t) (mem_univ _)).hasMFDerivAt univ_mem
      have e2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => ε * P.1.k * t) t ((1 : ℝ →L[ℝ] ℝ).smulRight (ε * (P.1.k : ℝ))) := by
        have := ((hasDerivAt_id t).const_mul (ε * (P.1.k : ℝ))).hasFDerivAt
        rw [mul_one] at this
        exact this.hasMFDerivAt
      have e3 := (e1.comp t e2).mfderiv
      have e4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 ((ε * P.1.k * t : ℝ) : S¹)) t : ℝ →L[ℝ] E) 1 =
          (ε * P.1.T) • H.reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹)) := by
        refine (congrArg (fun T : ℝ →L[ℝ] E => T 1) e3).trans ?_
        change ((1 : ℝ) • (ε * P.1.k : ℝ)) • P.1.minPeriod • H.reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹)) = _
        rw [one_smul, smul_smul, mul_assoc, P.1.k_mul_minPeriod]
      have e5 := J.toCylJ.apply_reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹))
      rw [e4, show ((0 : ℝ), (ε * P.1.T) • H.reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹))) = (ε * P.1.T) • ((0 : ℝ), H.reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹))) by
        simp, map_smul]
      refine (congrArg (fun v => ((ε * P.1.T, 0) : ℝ × E) + (ε * P.1.T) • v) e5).trans ?_
      ext <;> simp
    · have hn := ((hB.mem_pts h).1 hx).resolve_left hp
      obtain ⟨y, hy⟩ := hB.exists_isNode hp hn
      obtain ⟨h1, h2, -⟩ := hB.nodal x y hy
      have ho : B.orbit x = none := (hB.orbit_none x).2 hp
      have hw : (B.ends d h).w m x = (d.δ m).δ none := congrArg _ ho
      have hc : ∀ᶠ y in 𝓝 x, ContinuousAt B.a y ∧ ContinuousAt B.u y := (hB.eventually_nhds hp).mono fun y hy => hB.continuousAt hy.1
      obtain ⟨φ, hφ, h3⟩ := (NodedSurface.isClassNear_iff_exists (hδ none) (hc.mono fun _ h => h.1)).1 h1
      refine ⟨φ, hφ, 0, B.a x, fun _ => B.u x, contMDiff_const, fun _ => rfl, fun t => ?_, ?_, fun f hf => ?_⟩
      · have e1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ => B.u x) t : ℝ →L[ℝ] E) = 0 := mfderiv_const
        rw [e1, _root_.zero_apply]
        change ((0 : ℝ × E) + J.Jtilde (B.u x) 0) = 0
        rw [map_zero, add_zero]
      · rw [hw]
        rw [EndClass] at h3
        simpa only [zero_mul, zero_add] using h3
      · obtain ⟨φ', hφ', h4⟩ := endClass_read_comp hk (hδ none) (hc.mono fun _ h => h.2) h2 hf
        have h5 := NodedSurface.endClass_change (f := fun y => f (B.u y)) hφ' hφ h4
        rw [hw]
        rwa [EndClass] at h5

/-- Data which differ by shifts of the floors and by the values at the punctures have the same points and weights. -/
theorem Rel.isoAlong [T2Space Q] {Y : NodedSurface} {B : BuildingData H X} {B' : BuildingData H Y} {φ : X.Iso Y} (r : B.Rel (B'.pull φ))
    (ho : ∀ x, B'.orbit (φ.φ x) = B.orbit x) (hB : B.IsBuilding k δ) (hB' : B'.IsBuilding k δ) (h : B.punct.Finite) (h' : B'.punct.Finite) :
    IsoAlong φ (B.ends d h) (B'.ends d h') B.u B'.u := by
  have hp : ∀ x, φ.φ x ∈ B'.punct ↔ x ∈ B.punct := fun x => by
    have h1 := r.punct
    rw [punct_pull] at h1
    exact Set.ext_iff.1 h1 x
  have hn : ∀ x, φ.φ x ∈ Y.nodalPts ↔ x ∈ X.nodalPts := fun x => Set.ext_iff.1 φ.preimage_nodalPts x
  refine ⟨fun x => ?_, fun m x _ => congrArg _ (ho x), fun x hx => r.comm_u x fun h1 => hx (Or.inl h1)⟩
  rw [hB.mem_pts, hB'.mem_pts, hp, hn]

end BuildingData

/-! ## 2. The forms along a building -/

namespace Building

variable {d : WeightSequence J} {α α' α'' : Building H 3 (d.δ 0).δ} {m m₀ : ℕ}

variable (d α) in
/-- The points of `α` with their weights. -/
def ends : EndSystem α.dom := α.data.ends d α.isBuilding.finite_punct

variable (d α) in
/-- **The space of the `(0,1)`-forms along `α` of class `(2 + m, δ_m)`**; for `m = 0` this is the fibre `μ(α)` of the strong bundle over `α`, of
class `(2, δ₀)`. -/
def mu (m : ℕ) : Submodule ℝ (α.dom.S → E2 →L[ℝ] ℝ × E) := (α.ends d).along J.Jtilde α.data.u 2 m

/-- The points with weights are the punctures and the nodal points. -/
theorem mem_pts_ends {x : α.dom.S} : x ∈ (α.ends d).pts ↔ x ∈ α.data.punct ∨ x ∈ α.dom.nodalPts := α.isBuilding.mem_pts _

/-- The weight at a puncture is that of its periodic orbit. -/
theorem ends_w (x : α.dom.S) : (α.ends d).w m x = (d.δ m).δ (α.data.orbit x) := rfl

/-- `α` is of class `(3 + m, δ_m)`. -/
def IsLevel (d : WeightSequence J) (α : Building H 3 (d.δ 0).δ) (m : ℕ) : Prop := α.data.IsBuilding (2 + m + 1) (d.δ m).δ

theorem isLevel_iff : α.IsLevel d m ↔ α.data.IsBuilding (3 + m) (d.δ m).δ := by rw [IsLevel, show 2 + m + 1 = 3 + m by omega]

theorem isLevel_zero : α.IsLevel d 0 := α.isBuilding

theorem IsLevel.isCylMap (h : α.IsLevel d m) : (α.ends d).IsCylMap J.Jtilde (2 + m + 1) m α.data.a α.data.u :=
  BuildingData.IsBuilding.isCylMap h (by omega) _

/-! ## 3. The action of the isomorphisms and of the shifts -/

section Action

variable [T2Space Q]

/-- Isomorphisms of buildings preserve the points, the weights and the map `u`. -/
theorem Iso.isoAlong (f : α.Iso α') : IsoAlong f.φ (α.ends d) (α'.ends d) α.data.u α'.data.u :=
  f.rel.isoAlong (fun x => f.orbit le_rfl (d.δ 0).pos (d.δ 0).lt x) α.isBuilding α'.isBuilding _ _

/-- **The action of an isomorphism `φ : α → α'` on the forms**: `e ↦ e ∘ Tφ⁻¹`, a linear isomorphism `μ(α) → μ(α')` on every level. -/
def Iso.act (f : α.Iso α') (m : ℕ) : α.mu d m ≃ₗ[ℝ] α'.mu d m := f.isoAlong.push J.Jtilde 2 m

theorem Iso.act_apply (f : α.Iso α') (e : α.mu d m) (y : α'.dom.S) (v : E2) :
    (f.act m e).1 y v = e.1 (f.φ.symm.φ y) (f.φ.symm.D y v) := rfl

/-- `(φ_* e)(φ(x)) (Tφ(x) v) = e(x) v`. -/
theorem Iso.act_apply_φ (f : α.Iso α') (e : α.mu d m) (x : α.dom.S) (v : E2) : (f.act m e).1 (f.φ.φ x) (f.φ.D x v) = e.1 x v :=
  pushForm_φ f.φ e.1 x v

theorem Iso.act_refl (e : α.mu d m) : (Iso.refl α).act m e = e := Subtype.ext (pushForm_refl e.1)

theorem Iso.act_trans (f : α.Iso α') (g : α'.Iso α'') (e : α.mu d m) : (f.trans g).act m e = g.act m (f.act m e) :=
  Subtype.ext (pushForm_trans f.φ g.φ e.1)

theorem Iso.act_symm (f : α.Iso α') (e : α'.mu d m) : f.symm.act m e = (f.act m).symm e := rfl

end Action

section Change

variable (hδ : ∀ o, 0 ≤ (d.δ 0).δ o) (a' : α.dom.S → ℝ) (u' : α.dom.S → Q) (c : ℕ → ℝ)
  (ha : ∀ x, x ∉ α.data.punct → a' x = α.data.a x + c (α.data.floor x)) (hu : ∀ x, x ∉ α.data.punct → u' x = α.data.u x)

/-- **Shifts of the floors, and other values at the punctures, do not change the space of the forms**: it is defined for `[ũ]`. -/
theorem mu_change : (α.change hδ a' u' c ha hu).mu d m = α.mu d m :=
  EndSystem.along_congr (W := α.ends d) fun y hy => hu y fun h => hy (Or.inl h)

/-- **The shifts act trivially**. -/
theorem act_changeIso [T2Space Q] (e : α.mu d m) : ((α.changeIso hδ a' u' c ha hu).act m e).1 = e.1 := pushForm_refl e.1

end Change

/-! ## 4. The Cauchy–Riemann form of a building -/

variable (d α) in
/-- **The form `½ (T ũ + J̃ T ũ j)`**, with the value `0` at the punctures and nodal points. -/
def crSection : α.dom.S → E2 →L[ℝ] ℝ × E := crForm (α.ends d).pts J.Jtilde α.data.a α.data.u

theorem crSection_apply {x : α.dom.S} (h1 : x ∉ α.data.punct) (h2 : x ∉ α.dom.nodalPts) (v : E2) :
    α.crSection d x v = (1 / 2 : ℝ) • (α.dom.tmap α.data.a α.data.u x v +
      J.Jtilde (α.data.u x) (α.dom.tmap α.data.a α.data.u x (α.dom.j.J x v))) :=
  crForm_of_notMem (fun h => (mem_pts_ends.1 h).elim h1 h2) v

/-- **`½ (T ũ + J̃ T ũ j)` is of class `(2 + m, δ_m)` for a building of class `(3 + m, δ_m)`.** -/
theorem IsLevel.crSection_mem [HasProperEmbedding E Q] (h : α.IsLevel d m) : α.crSection d ∈ α.mu d m := by
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  exact h.isCylMap.crForm_mem hΦ J.toCylJ.smooth J.toCylJ.sq le_rfl

/-- **`½ (T ũ + J̃ T ũ j)` lies in the fibre**: it is of class `(2, δ₀)`, with the weights of the periodic orbits of the building. -/
theorem crSection_mem [HasProperEmbedding E Q] (α : Building H 3 (d.δ 0).δ) : α.crSection d ∈ α.mu d 0 := isLevel_zero.crSection_mem

/-- **The Cauchy–Riemann form is equivariant**: `φ_* ½ (T ũ + J̃ T ũ j) = ½ (T ũ' + J̃ T ũ' j')` for an isomorphism `φ : α → α'`. -/
theorem pushForm_crSection [T2Space Q] (f : α.Iso α') : α'.crSection d = pushForm (ℝ × E) f.φ (α.crSection d) := by
  obtain ⟨c, hc⟩ := f.comm_a
  refine push_crForm f.φ (α.ends d).finite_pts f.isoAlong.pts (c := fun x => c (α.data.floor x))
    (α.isBuilding.floor_const.comp c) (fun x hx => hc x fun h => hx (Or.inl h)) f.isoAlong.map fun y hy => ?_
  have h1 : y ∉ α'.data.punct ∧ y ∉ α'.dom.nodalPts := not_or.1 fun h => hy (mem_pts_ends.2 h)
  exact ⟨(α'.isBuilding.contMDiffAt_a le_rfl h1.1 h1.2).mdifferentiableAt one_ne_zero,
    (α'.isBuilding.contMDiffAt_u le_rfl h1.1 h1.2).mdifferentiableAt one_ne_zero⟩

theorem act_crSection [T2Space Q] [HasProperEmbedding E Q] (f : α.Iso α') :
    f.act 0 ⟨α.crSection d, α.crSection_mem⟩ = ⟨α'.crSection d, α'.crSection_mem⟩ := Subtype.ext (pushForm_crSection f).symm

/-- The Cauchy–Riemann form does not depend on the shifts, nor on the values at the punctures. -/
theorem crSection_change [T2Space Q] (hδ : ∀ o, 0 ≤ (d.δ 0).δ o) (a' : α.dom.S → ℝ) (u' : α.dom.S → Q) (c : ℕ → ℝ)
    (ha : ∀ x, x ∉ α.data.punct → a' x = α.data.a x + c (α.data.floor x)) (hu : ∀ x, x ∉ α.data.punct → u' x = α.data.u x) :
    (α.change hδ a' u' c ha hu).crSection d = α.crSection d :=
  (pushForm_crSection (α.changeIso hδ a' u' c ha hu)).trans (pushForm_refl _)

/-! ## 5. The fibre in a fixed sc-Banach space (14.2) -/

section Fibre

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Φ : Q → V} {Pr : V → Cx V →L[ℝ] Cx V}

variable (d α V) in
/-- **The model space**: the `(0,1)`-forms on the domain of `α` with values in `(ℝ × V) ⊗ ℂ`, on level `m` of class `(2 + m, δ_m)`. It depends on
the domain, the punctures and their orbits, and not on the map. -/
def formSp : ScBanach := ((α.ends d).cxBundle V).sp 2 le_rfl

variable (d α Φ Pr) in
/-- The fibre in the model space: the `ξ` with `Pr(Φ(u)) ξ = ξ`. -/
def fibSub : Submodule ℝ (α.formSp d V 0) := (α.ends d).fibSub α.data.u Φ Pr 2 le_rfl

/-- **The fibre over `α`, on level `m`, is the space of the forms along `α` of class `(2 + m, δ_m)`**, for a building of class `(3 + m₀, δ_{m₀})`
and `m ≤ m₀ + 1`: the levels `m ≤ m₀` and `m ≤ m₀ + 1` are the two filtrations of a strong bundle. -/
def fibEquiv (hΦ : IsProperEmbedding E Φ) (hPr : IsCxProj J.Jtilde Φ Pr) (h : α.IsLevel d m₀) (hm : m ≤ m₀ + 1) :
    (α.formSp d V).levelSub (α.fibSub d Φ Pr) m ≃ₗ[ℝ] α.mu d m :=
  EndSystem.fibEquiv hΦ J.toCylJ.smooth J.toCylJ.sq hPr (by omega) le_rfl (by omega) h.isCylMap.target

/-- The values: `ξ(y) = (e(y))^ - i (J̃ e(y))^`. -/
theorem fibEquiv_apply (hΦ : IsProperEmbedding E Φ) (hPr : IsCxProj J.Jtilde Φ Pr) (h : α.IsLevel d m₀) (hm : m ≤ m₀ + 1)
    (ξ : (α.formSp d V).levelSub (α.fibSub d Φ Pr) m) (y : α.dom.S) :
    embC Φ J.Jtilde (α.data.u y) ∘L (fibEquiv hΦ hPr h hm ξ).1 y = ((α.ends d).cxBundle V).ev le_rfl m y ξ.1 :=
  EndSystem.fibEquiv_apply hΦ J.toCylJ.smooth J.toCylJ.sq hPr _ _ _ _ ξ y

/-- **The projection of the model space onto the fibre**, on the levels `m ≤ m₀ + 1`. -/
theorem IsLevel.exists_levelProj (h : α.IsLevel d m₀) (hΦ : IsProperEmbedding E Φ) (hPr : IsCxProj J.Jtilde Φ Pr) (hm : m ≤ m₀ + 1) :
    ∃ T : α.formSp d V m →L[ℝ] α.formSp d V m, (∀ ξ, T (T ξ) = T ξ) ∧ (∀ ξ, T ξ = ξ ↔ ξ ∈ (α.formSp d V).levelSub (α.fibSub d Φ Pr) m) ∧
      ∀ ξ y, ((α.ends d).cxBundle V).ev le_rfl m y (T ξ) = Pr (Φ (α.data.u y)) ∘L ((α.ends d).cxBundle V).ev le_rfl m y ξ := by
  obtain ⟨T, h1, h2, h3⟩ := h.isCylMap.target.exists_levelProj hΦ.contMDiff hPr (by omega) le_rfl (show 2 + m ≤ 2 + m₀ + 1 by omega)
  exact ⟨T, h2, h3, h1⟩

/-- **The fibre over a building of class `(3 + m, δ_m)` for all `m` is an sc-subspace** of the model space. -/
theorem isScSubspace_fibSub (h : ∀ m, α.IsLevel d m) (hΦ : IsProperEmbedding E Φ) (hPr : IsCxProj J.Jtilde Φ Pr) :
    (α.formSp d V).IsScSubspace (α.fibSub d Φ Pr) := by
  exact EndSystem.isScSubspace_fibSub (fun k => ⟨2 + k + 1, by omega, k, (h k).isCylMap.target⟩) hΦ.contMDiff hPr le_rfl

/-- **The fibre of the strong bundle over a building.** There are `N`, a proper embedding `Φ : Q → ℝᴺ` and a smooth family `Pr` of complex linear
projections of `(ℝ × ℝᴺ) ⊗ ℂ` onto the images of `T(ℝ × Q)`, the same for all buildings, such that over every building of class `(3 + m₀, δ_{m₀})` the
forms of class `(2 + m, δ_m)`, `m ≤ m₀ + 1`, are the image of a bounded projection of level `m` of the model space. -/
theorem exists_fibre [HasProperEmbedding E Q] (J : H.CompatibleJ) : ∃ (N : ℕ) (Φ : Q → RN N) (Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)),
    IsProperEmbedding E Φ ∧ IsCxProj J.Jtilde Φ Pr ∧ ∀ (d : WeightSequence J) (α : Building H 3 (d.δ 0).δ) (m₀ m : ℕ), α.IsLevel d m₀ → m ≤ m₀ + 1 →
      (∃ T : α.formSp d (RN N) m →L[ℝ] α.formSp d (RN N) m, (∀ ξ, T (T ξ) = T ξ) ∧
        ∀ ξ, T ξ = ξ ↔ ξ ∈ (α.formSp d (RN N)).levelSub (α.fibSub d Φ Pr) m) ∧
      Nonempty ((α.formSp d (RN N)).levelSub (α.fibSub d Φ Pr) m ≃ₗ[ℝ] α.mu d m) := by
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨Pr, hPr⟩ := exists_isCxProj hΦ J.toCylJ.smooth J.toCylJ.sq
  refine ⟨N, Φ, Pr, hΦ, hPr, fun d α m₀ m h hm => ⟨?_, ⟨fibEquiv hΦ hPr h hm⟩⟩⟩
  obtain ⟨T, h1, h2, -⟩ := h.exists_levelProj hΦ hPr hm
  exact ⟨T, h1, h2⟩

end Fibre

/-! ## 6. Change of the complex structure, and forms which are not zero -/

/-- **Change of the complex structure of the domain** (14.4): `e ↦ e ∘ ½ (id - j κ)`, for a structure `κ` which is `j` near the punctures and nodal
points, and for which `½ (id - j κ)` is injective, for example `κ` near `j` (`shiftJ_injective_of_norm_lt`). -/
def shiftEquiv (κ : AlmostComplexStructure E2 α.dom.S) (hκ : ∀ x ∈ (α.ends d).pts, ∀ᶠ z in 𝓝 x, κ.J z = α.dom.j.J z)
    (hi : ∀ y, Injective (shiftJ α.dom.j κ y)) : α.mu d m ≃ₗ[ℝ] ((α.ends d).withJ κ).along J.Jtilde α.data.u 2 m :=
  EndSystem.shiftEquiv hκ hi

/-- At every point which is not a puncture or a nodal point there is a form which is not zero. -/
theorem IsLevel.exists_form_ne_zero [HasProperEmbedding E Q] (h : α.IsLevel d m₀) (hm : m ≤ m₀ + 1) {y : α.dom.S} (h1 : y ∉ α.data.punct)
    (h2 : y ∉ α.dom.nodalPts) : ∃ e ∈ α.mu d m, e y ≠ 0 := by
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  exact h.isCylMap.target.exists_form_ne_zero hΦ J.toCylJ.smooth J.toCylJ.sq (by omega) le_rfl (by omega) fun h' => (mem_pts_ends.1 h').elim h1 h2

end Building

/-! ## 7. An example -/

open Ellipsoid in
/-- **An example**: over `S³`, with the non-degenerate structure of an ellipsoid with irrational `b`, there is a building of height two with one
interface pair, over an orbit `P` with covering number `2`. The weights at the two punctures are `δ_m(P)`. It is of class `(3 + m, δ_m)` for all `m`, so
the fibre is an sc-subspace of the model space, and `½ (T ũ + J̃ T ũ j)` is of class `(2 + m, δ_m)` for all `m`. The spaces of forms are not zero. -/
theorem exists_forms_height_two {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (d : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (d.δ 0).δ) (P : orbits (ellSH hb)) (z z' : α.dom.S),
      α.data.top = 1 ∧ α.data.IsIface z z' ∧ P.1.k = 2 ∧ (∀ m, (α.ends d).w m z = (d.δ m).δ (some P) ∧ (α.ends d).w m z' = (d.δ m).δ (some P)) ∧
        (∀ m, α.IsLevel d m) ∧ (∀ m, α.crSection d ∈ α.mu d m) ∧ (∀ m, ∃ e ∈ α.mu d m, e ≠ 0) ∧
        ∃ (N : ℕ) (Φ : S3 → RN N) (Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)), IsProperEmbedding R3 Φ ∧ IsCxProj (ellCJ hb).Jtilde Φ Pr ∧
          (α.formSp d (RN N)).IsScSubspace (α.fibSub d Φ Pr) := by
  obtain ⟨d⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  let P : orbits (ellSH hb) := ⟨circOrb hb 2 one_le_two, isReebOrbit_circle hb 2 one_le_two⟩
  let γ : EmbeddedLoop R3 S3 := ⟨circ b, isEmbeddedLoop_circ hb⟩
  have hγ : γ ∈ P.1.reps := rfl
  let α : Building (ellSH hb) 3 (d.δ 0).δ := towerBuilding (γ.1 0) 1 hγ le_rfl _
  have hl : ∀ m, α.IsLevel d m := fun m => isBuilding_tower (γ.1 0) 1 hγ (by omega) (d.δ m).δ
  have h1 : α.data.orbit (cp 0 zeroS) = some P := tower_orbit P γ (γ.1 0) 1 ((tower_punct P γ (γ.1 0) 1 _).2 ⟨0, Or.inl rfl⟩)
  have h2 : α.data.orbit (cp 1 inftyS) = some P := tower_orbit P γ (γ.1 0) 1 ((tower_punct P γ (γ.1 0) 1 _).2 ⟨1, Or.inr rfl⟩)
  obtain ⟨φ, hφ⟩ := α.dom.exists_isHolChart (cp 0 zeroS)
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem (α.isBuilding.eventually_punct (cp 0 zeroS))
  obtain ⟨-, hy1, hy2, -⟩ := hs (s, 0) le_rfl
  obtain ⟨N, Φ, Pr, hΦ, hPr, -⟩ := Building.exists_fibre (ellCJ hb)
  refine ⟨d, α, P, cp 0 zeroS, cp 1 inftyS, rfl, (tower_iface P γ (γ.1 0) 1 _ _).2 ⟨0, rfl, rfl⟩, rfl, fun m => ⟨congrArg _ h1, congrArg _ h2⟩, hl,
    fun m => (hl m).crSection_mem, fun m => ?_, N, Φ, Pr, hΦ, hPr, Building.isScSubspace_fibSub hl hΦ hPr⟩
  obtain ⟨e, he, hne⟩ := (hl m).exists_form_ne_zero (Nat.le_succ m) hy1 hy2
  exact ⟨e, he, fun h => hne (by rw [h]; rfl)⟩

end SFT
