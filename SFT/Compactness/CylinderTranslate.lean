import SFT.Compactness.CylinderDilation
import SFT.Compactness.FloorForms
import SFT.Compactness.HeightBound
import SFT.Compactness.Contraction
import SFT.Compactness.InsertNeck
import SFT.Compactness.NeckKind
import SFT.Compactness.OffPoints

/-!
# The shifts of the trivial cylinders can be changed

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.1, 7.2 and 10.2.4.  Curves `F_n = (a_n, u_n)` on noded surfaces `Y_n` have limit data on `X`.  A trivial cylinder of the limit to which no neck is attached is a trivial cylinder of `F_n`, and an automorphism of `Y_n` translates it in the
direction of `ℝ`.  So the shifts of `F_n` on it can be prescribed, and it can be put on a given level.  The statements and the proofs are ours.

* `toY_inj`: on a part of `X` whose nodes are not resolved the map `X → Y_n` is injective.
* **`exists_translate`**: the automorphism of `Y_n` for given translations.
* `kind_ne_none`: the ends of a trivial cylinder of the limit are not of the form of a constant map.
* **`translatesExist`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ} {N M : ℕ} {Φ : Q → RN N} {Y : ℕ → NodalSurface M} {D : GluedSeq Y}

/-! ## 1. A part of `X` whose nodes are not resolved -/

theorem isClopen_component {X : NodalSurface M} (x : X.S) : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, p1ut_isOpen_comp X x⟩

/-- **The map to `Y_n` is injective** on a union of components none of whose nodes is resolved, and other points have other images. -/
theorem toY_inj {G : Set D.X.S} {n : ℕ} (hGc : ∀ x ∈ G, connectedComponent x ⊆ G) (hG0 : ∀ y : nodalPts D.X, y.1 ∈ G → (D.c n).at' y = 0) {p q : D.X.S} (hp : p ∈ D.𝒟.dom (D.c n)) (hq : q ∈ D.𝒟.dom (D.c n)) (hqG : q ∈ G) (h : D.toY n p = D.toY n q) : p = q := by
  rcases (GluedPresentation.toY_eq_iff (P := D.presentation) hp hq).1 h with h1 | ⟨x, h0, -, h2, -⟩
  · exact h1
  · have h3 := (GluedPresentation.cdisk_subset (isClopen_component q) (partner x) (SmallDiskStructure.disk_subset_cdisk _ _ h2)).1 mem_connectedComponent
    have h4 := hG0 _ (hGc q hqG h3)
    rw [PlumbingPar.at_partner] at h4
    exact absurd h4 h0

theorem component_of_mem {G : Set D.X.S} {n : ℕ} (hGc : ∀ x ∈ G, connectedComponent x ⊆ G) (hG0 : ∀ y : nodalPts D.X, y.1 ∈ G → (D.c n).at' y = 0) {x : D.X.S} (hx : x ∈ G) :
    (∀ p ∈ connectedComponent x, p ∈ D.𝒟.dom (D.c n)) ∧ D.toY n '' connectedComponent x = connectedComponent (D.toY n x) :=
  image_component (P := D.presentation) fun y hy => hG0 y (hGc x hx hy)

/-! ## 2. The translation -/

/-- **The translation of the trivial cylinders.**  Let `G` be a union of components of `X` with two special points each, none of whose nodes is resolved, whose images in `Y_n` are trivial cylinders of `F_n`; and let `s` be a function, constant on the components and `0` off `G`.  There is an automorphism `A` of `Y_n` which preserves the components, preserves the
special points and the rays there, is the identity off the image of `G`, and `F_n ∘ A` is `F_n` shifted by `s`. -/
theorem exists_translate {n : ℕ} {B : BuildingData H (NodedSurface.ofNodal (Y n))} {G : Set D.X.S} (hGc : ∀ x ∈ G, connectedComponent x ⊆ G) (hG0 : ∀ y : nodalPts D.X, y.1 ∈ G → (D.c n).at' y = 0) (hGv : ∀ x ∈ G, B.IsVertCyl (D.toY n x))
    (hG2 : ∀ x ∈ G, ∃ w w', w ≠ w' ∧ D.X.special ∩ connectedComponent x = {w, w'}) (hGm : ∀ i, D.X.marked i ∈ G → (Y n).marked i ∈ B.special) {s : D.X.S → ℝ} (hs : IsLocallyConstant s) (hs0 : ∀ x ∉ G, s x = 0) :
    ∃ A : (Y n).Iso (Y n), (∀ y, A.φ y ∈ connectedComponent y) ∧ (∀ y ∈ (Y n).special, A.φ y = y ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A.φ y : E2 →L[ℝ] E2) v = ρ • v) ∧
      (∀ p ∈ D.𝒟.dom (D.c n), p ∉ D.X.special → B.a (A.φ (D.toY n p)) = B.a (D.toY n p) + s p ∧ B.u (A.φ (D.toY n p)) = B.u (D.toY n p)) ∧ ∀ p ∈ D.𝒟.dom (D.c n), p ∉ G → A.φ (D.toY n p) = D.toY n p := by
  classical
  have key : ∀ C : ConnectedComponents (Y n).S, ∃ (z z' : (Y n).S) (φ φ' : OpenPartialHomeomorph (Y n).S ℂ) (l : ℝ), 0 < l ∧ ∀ x ∈ G, (D.toY n x : ConnectedComponents (Y n).S) = C →
      (NodedSurface.ofNodal (Y n)).IsCylCoord z z' φ φ' ∧ z ∈ connectedComponent (D.toY n x) ∧ (Y n).special ∩ connectedComponent (D.toY n x) ⊆ {z, z'} ∧ (∀ p ∈ connectedComponent x, D.toY n p = z ∨ D.toY n p = z' → p ∈ D.X.special) ∧
      ∃ t : ℝ, l = Real.exp (-2 * Real.pi * t) ∧ ∀ r : ℝ × ℝ, B.a ((NodedSurface.ofNodal (Y n)).polar φ (r + (t, 0))) = B.a ((NodedSurface.ofNodal (Y n)).polar φ r) + s x ∧ B.u ((NodedSurface.ofNodal (Y n)).polar φ (r + (t, 0))) = B.u ((NodedSurface.ofNodal (Y n)).polar φ r) := by
    intro C
    by_cases hC : ∃ x ∈ G, (D.toY n x : ConnectedComponents (Y n).S) = C
    · obtain ⟨x, hx, rfl⟩ := hC
      obtain ⟨-, z, -, z', -, h1, φ, φ', h2, P, -, γ, -, c, h3⟩ := hGv x hx
      obtain ⟨hd, him⟩ := component_of_mem (n := n) hGc hG0 hx
      have hz : z ∈ connectedComponent (D.toY n x) := (h1.symm ▸ mem_insert z {z'} : z ∈ B.special ∩ connectedComponent (D.toY n x)).2
      have hT := P.1.T_pos
      refine ⟨z, z', φ, φ', Real.exp (-2 * Real.pi * (s x / P.1.T)), Real.exp_pos _, fun x' hx' he => ?_⟩
      have hx1 : D.toY n x' ∈ connectedComponent (D.toY n x) := by
        rw [← ConnectedComponents.coe_eq_coe.1 he]; exact mem_connectedComponent
      rw [← him] at hx1
      obtain ⟨q, hq, hq'⟩ := hx1
      have hd' := (component_of_mem (n := n) hGc hG0 hx').1 x' mem_connectedComponent
      have hqx := toY_inj hGc hG0 (hd q hq) hd' hx' hq'
      subst hqx
      have hcc := connectedComponent_eq hq
      have hsx : s q = s x := hs.apply_eq_of_isPreconnected isPreconnected_connectedComponent hq mem_connectedComponent
      have he' : connectedComponent (D.toY n q) = connectedComponent (D.toY n x) := ConnectedComponents.coe_eq_coe.1 he
      have hsp : ∀ p ∈ connectedComponent x, p ∈ D.X.special → D.toY n p ∈ B.special ∩ connectedComponent (D.toY n x) := fun p hp hps => by
        refine ⟨?_, him ▸ mem_image_of_mem _ hp⟩
        rcases hps with ⟨i, rfl⟩ | h
        · rw [show D.toY n (D.X.marked i) = (Y n).marked i from GluedPresentation.toY_marked (P := D.presentation) n i]; exact hGm i (hGc x hx hp)
        · exact Or.inr ((GluedPresentation.toY_mem_nodalPts_iff (P := D.presentation) (hd p hp)).2 h)
      obtain ⟨w, w', hw, hww⟩ := hG2 x hx
      have hwm : w ∈ D.X.special ∩ connectedComponent x := hww.symm ▸ mem_insert _ _
      have hwm' : w' ∈ D.X.special ∩ connectedComponent x := hww.symm ▸ mem_insert_of_mem _ rfl
      have hne : D.toY n w ≠ D.toY n w' := fun h => hw (toY_inj hGc hG0 (hd w hwm.2) (hd w' hwm'.2) (hGc x hx hwm'.2) h)
      have hw1 : D.toY n w = z ∨ D.toY n w = z' := by have := hsp w hwm.2 hwm.1; rw [h1] at this; exact this
      have hw2 : D.toY n w' = z ∨ D.toY n w' = z' := by have := hsp w' hwm'.2 hwm'.1; rw [h1] at this; exact this
      refine ⟨h2, he' ▸ hz, ?_, ?_, s x / P.1.T, rfl, fun r => ?_⟩
      · rw [he']
        rintro y ⟨hy1, hy2⟩
        refine (h1 ▸ (⟨?_, hy2⟩ : y ∈ B.special ∩ connectedComponent (D.toY n x)) : y ∈ ({z, z'} : Set (NodedSurface.ofNodal (Y n)).S))
        rcases hy1 with ⟨i, rfl⟩ | h
        · have h5 := hy2
          rw [← him] at h5
          obtain ⟨p, hp, hp'⟩ := h5
          have h6 : D.X.marked i = p := toY_inj hGc hG0 (SmallDiskStructure.marked_mem_dom i) (hd p hp) (hGc x hx hp) ((GluedPresentation.toY_marked (P := D.presentation) n i).trans hp'.symm)
          exact hGm i (h6 ▸ hGc x hx hp)
        · exact Or.inr h
      · rw [← hcc]
        intro p hp h
        have h5 : D.toY n p = D.toY n w ∨ D.toY n p = D.toY n w' := by
          rcases h with h | h <;> rcases hw1 with a | a <;> rcases hw2 with b | b
          all_goals first | exact absurd (a.trans b.symm) hne | exact Or.inl (h.trans a.symm) | exact Or.inr (h.trans b.symm)
        rcases h5 with h5 | h5
        · rw [toY_inj hGc hG0 (hd p hp) (hd w hwm.2) (hGc x hx hwm.2) h5]; exact hwm.1
        · rw [toY_inj hGc hG0 (hd p hp) (hd w' hwm'.2) (hGc x hx hwm'.2) h5]; exact hwm'.1
      · rw [(h3 _).1, (h3 _).2, (h3 r).1, (h3 r).2, hsx]
        refine ⟨?_, by simp⟩
        simp only [Prod.fst_add]
        field_simp; ring
    · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
      obtain ⟨φ, -, -⟩ := exists_holChart (Y n) (Y n).j y
      exact ⟨y, y, φ, φ, 1, one_pos, fun x hx h => absurd ⟨x, hx, h⟩ hC⟩
  choose z z' φ φ' l hl hkey using key
  let T : CylDil (Y n) :=
    { U := {y | ∃ x ∈ G, (D.toY n x : ConnectedComponents (Y n).S) = y}
      z := z, z' := z', φ := φ, φ' := φ', l := l
      comp := by
        rintro y ⟨x, hx, h⟩ y' hy'
        exact ⟨x, hx, h.trans (CylDil.coe_eq hy').symm⟩
      l_pos := hl
      coord := by rintro y ⟨x, hx, h⟩; exact (hkey _ x hx h).1
      mem := by
        rintro y ⟨x, hx, h⟩
        rw [← ConnectedComponents.coe_eq_coe.1 h]; exact (hkey _ x hx h).2.1
      special := by
        rintro y ⟨x, hx, h⟩
        rw [← ConnectedComponents.coe_eq_coe.1 h]; exact (hkey _ x hx h).2.2.1 }
  have hoff : ∀ p ∈ D.𝒟.dom (D.c n), p ∉ G → T.iso.φ (D.toY n p) = D.toY n p := fun p hp hpG => by
    refine CylDil.map_of_notMem ?_
    rintro ⟨x, hx, h⟩
    have h1 : D.toY n p ∈ connectedComponent (D.toY n x) := by
      rw [ConnectedComponents.coe_eq_coe.1 h]; exact mem_connectedComponent
    obtain ⟨hd, him⟩ := component_of_mem (n := n) hGc hG0 hx
    rw [← him] at h1
    obtain ⟨q, hq, hq'⟩ := h1
    exact hpG (toY_inj hGc hG0 hp (hd q hq) (hGc x hx hq) hq'.symm ▸ hGc x hx hq)
  refine ⟨T.iso, fun y => CylDil.map_mem_component y, fun y hy => ⟨CylDil.map_special hy, CylDil.mfderiv_special hy⟩, fun p hp hps => ?_, hoff⟩
  by_cases hpG : p ∈ G
  · have hU : D.toY n p ∈ T.U := ⟨p, hpG, rfl⟩
    obtain ⟨h1, h2, -, h4, t, ht, h5⟩ := hkey _ p hpG rfl
    have hne : D.toY n p ≠ z' (D.toY n p) := fun h => hps (h4 p mem_connectedComponent (Or.inr h))
    have hne' : D.toY n p ≠ z (D.toY n p) := fun h => hps (h4 p mem_connectedComponent (Or.inl h))
    have h6 : D.toY n p ∈ (φ (D.toY n p)).source := by
      rw [h1.source]
      refine ⟨?_, hne⟩
      change D.toY n p ∈ connectedComponent (z (D.toY n p))
      rw [← connectedComponent_eq h2]; exact mem_connectedComponent
    have h7 : φ (D.toY n p) (D.toY n p) ≠ 0 := fun h => hne' (by
      exact ((φ (D.toY n p)).left_inv h6).symm.trans ((congrArg (φ (D.toY n p)).symm h).trans h1.symm_zero))
    obtain ⟨r, hr⟩ : ∃ r : ℝ × ℝ, expPolar r = φ (D.toY n p) (D.toY n p) := by
      obtain ⟨r, hr, -⟩ := exists_expPolar_eq h7
      exact ⟨r, hr⟩
    have h8 : (NodedSurface.ofNodal (Y n)).polar (φ (D.toY n p)) r = D.toY n p := by
      change (φ (D.toY n p)).symm (expPolar r) = _
      rw [hr]; exact (φ (D.toY n p)).left_inv h6
    have h9 : T.iso.φ (D.toY n p) = (NodedSurface.ofNodal (Y n)).polar (φ (D.toY n p)) (r + (t, 0)) := by
      have := CylDil.map_polar hU ht r
      rw [show T.φ (D.toY n p) = φ (D.toY n p) from rfl] at this
      rw [h8] at this
      exact this
    rw [h9, (h5 r).1, (h5 r).2, h8]
    exact ⟨rfl, rfl⟩
  · rw [hoff p hp hpG, hs0 p hpG, add_zero]
    exact ⟨rfl, rfl⟩

/-! ## 3. The ends of a trivial cylinder of the limit -/

/-- **The ends of a trivial cylinder are not of the form of a constant map**, for a positive rate: on the cylinder `a₀` is not bounded near a special point. -/
theorem kind_ne_none {X : NodalSurface M} {a₀ : X.S → ℝ} {u₀ : X.S → Q} {x₀ x : X.S} (h : IsLimitCyl H X a₀ u₀ x₀) (hx : x ∈ nodalPts X ∪ range X.marked) (hxc : x ∈ connectedComponent x₀) {χ : OpenPartialHomeomorph X.S ℂ} (hχ : (NodedSurface.ofNodal X).IsHolChart χ x)
    {S C μ c m : ℝ} {q : Q} {κ : EndKind H} (hμ : 0 < μ) (hd : DecaysOn S C μ False 0 fun p => neckRead Φ a₀ u₀ χ.symm p - neckModel Φ κ c m q p) : κ ≠ none := by
  rintro rfl
  obtain ⟨-, z, z', h1, φ, φ', h2, P, γ, -, c', h3⟩ := h
  have hT := P.1.T_pos
  obtain ⟨ψ, T, hψ, hT0, h4⟩ : ∃ (ψ : OpenPartialHomeomorph X.S ℂ) (T : ℝ), (NodedSurface.ofNodal X).IsHolChart ψ x ∧ T ≠ 0 ∧ ∀ s : ℝ, a₀ ((NodedSurface.ofNodal X).polar ψ (s, 0)) = T * s + c' := by
    have h5 : x ∈ ({z, z'} : Set X.S) := h1 ▸ ⟨hx, hxc⟩
    rcases h5 with rfl | h5
    · exact ⟨φ, P.1.T, h2.pos, hT.ne', fun s => (h3 (s, 0)).1⟩
    · refine ⟨φ', -P.1.T, (show x = z' from h5) ▸ h2.neg, neg_ne_zero.2 hT.ne', fun s => ?_⟩
      rw [h2.polar_neg, (h3 _).1]; simp
  set S' : ℝ := max S 0 with hS'
  have h6 : ∀ᶠ y in 𝓝[≠] x, |a₀ y - c| ≤ |C| := by
    have e1 : χ.source ∩ χ ⁻¹' ball 0 (Real.exp (-2 * Real.pi * S')) ∈ 𝓝 x := (χ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hχ.1, mem_ball_zero_iff.2 (by rw [show χ x = 0 from hχ.2.1, norm_zero]; exact Real.exp_pos _)⟩
    filter_upwards [nhdsWithin_le_nhds e1, self_mem_nhdsWithin] with y hy hyx
    have h0 : χ y ≠ 0 := fun h0 => hyx (χ.injOn hy.1 hχ.1 (h0.trans hχ.2.1.symm))
    obtain ⟨p, hp, -⟩ := exists_expPolar_eq h0
    have e2 := mem_ball_zero_iff.1 hy.2
    rw [← hp, GWMemoir.norm_expPolar, Real.exp_lt_exp] at e2
    have hp1 : S' < p.1 := by nlinarith [Real.pi_pos]
    have hp0 : 0 < p.1 := (le_max_right S 0).trans_lt hp1
    have e3 := hd.bound 0 (by norm_num) p ((le_max_left S 0).trans_lt hp1) False.elim
    rw [norm_iteratedFDeriv_zero] at e3
    have e4 : C * Real.exp (-(μ * p.1)) ≤ |C| := by
      have : Real.exp (-(μ * p.1)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      calc C * Real.exp (-(μ * p.1)) ≤ |C| * Real.exp (-(μ * p.1)) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg C)
        _ = |C| := mul_one _
    have e5 : (neckRead Φ a₀ u₀ χ.symm p - neckModel Φ (none : EndKind H) c m q p).1 = a₀ y - c := by
      rw [Prod.fst_sub, neckModel_fst, neckRead, hp, χ.left_inv hy.1]; simp [EndKind.slope]
    have e6 := (norm_fst_le _).trans (e3.trans e4)
    rwa [e5, Real.norm_eq_abs] at e6
  obtain ⟨s, h7, h8⟩ := (((tendsto_polar hψ).eventually h6).and (eventually_gt_atTop ((|C| + |c'| + |c|) / |T|))).exists
  rw [h4] at h7
  rw [div_lt_iff₀ (abs_pos.2 hT0)] at h8
  have hs : s * |T| ≤ |T * s| := by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self s) (abs_nonneg T)
  have h9 : |T * s| ≤ |T * s + c' - c| + |c'| + |c| := by
    calc |T * s| = |(T * s + c' - c) - c' + c| := by congr 1; ring
      _ ≤ |(T * s + c' - c) - c'| + |c| := abs_add_le _ _
      _ ≤ _ := by gcongr; exact abs_sub _ _
  linarith

/-! ## 4. The forms after the translation -/

/-- **The form at a special point after a translation**: only the shift changes. -/
theorem SpecialForm.translate {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {σ s : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {x : D.X.S} {χ : OpenPartialHomeomorph D.X.S ℂ} {κ : EndKind H} {S C μ : ℝ} {c m : ℕ → ℝ} {q : ℕ → Q} {c₀ m₀ : ℝ} {q₀ : Q}
    (h : SpecialForm D Φ a u σ a₀ u₀ x χ (fun _ => χ.symm) κ S C μ c m q c₀ m₀ q₀) (hx : Tendsto (fun n => ‖parAt x (D.c n)‖) atTop (𝓝 0)) (A : ∀ n, (Y n).Iso (Y n))
    (hA : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, 0 < p.1 → (parAt x (D.c n) ≠ 0 → p.1 < neckLen (parAt x (D.c n))) →
      a n ((A n).φ (D.toY n (χ.symm (expPolar p)))) = a n (D.toY n (χ.symm (expPolar p))) + s n x ∧ u n ((A n).φ (D.toY n (χ.symm (expPolar p)))) = u n (D.toY n (χ.symm (expPolar p)))) :
    SpecialForm (D.transAut A) Φ a u (fun n x => σ n x + s n x) a₀ u₀ x χ (fun _ => χ.symm) κ (max S 0) (max C 0) μ (fun n => c n + s n x) m q c₀ m₀ q₀ where
  near := by
    filter_upwards [h.near, hA, eventually_lt_neckLen hx 4] with n h1 h2 h3
    have h1' := decaysOn_mono_max h1
    have e1 : ∀ p : ℝ × ℝ, 0 < p.1 → (parAt x (D.c n) ≠ 0 → p.1 < neckLen (parAt x (D.c n))) →
        neckRead Φ (a n) (u n) (fun z => (D.transAut A).toY n (χ.symm z)) p - neckModel Φ κ (c n + s n x) (m n) (q n) p = neckRead Φ (a n) (u n) (fun z => D.toY n (χ.symm z)) p - neckModel Φ κ (c n) (m n) (q n) p := fun p hp hp' => by
      have e2 := h2 p hp hp'
      have e3 : neckRead Φ (a n) (u n) (fun z => (D.transAut A).toY n (χ.symm z)) p = (s n x, 0) + neckRead Φ (a n) (u n) (fun z => D.toY n (χ.symm z)) p := by
        refine Prod.ext ?_ ?_
        · exact e2.1.trans (add_comm _ _)
        · exact (congrArg Φ e2.2).trans (zero_add _).symm
      have e4 : ((c n + s n x, 0) : SFT.Tgt N) = (s n x, 0) + (c n, 0) := by rw [Prod.mk_add_mk, add_zero, add_comm]
      rw [e3, neckModel_shift κ (c n + s n x), neckModel_shift κ (c n), e4, add_assoc, add_sub_add_left_eq_sub]
    refine ⟨h1'.left.congr' fun p hp hp' => e1 p ((le_max_right S 0).trans_lt hp) fun h0 => ?_, fun h0 ϑ => (h1'.right h0 ϑ).congr' fun p hp hp' => e1 _ ?_ fun h0 => ?_⟩
    · have a1 := h3 h0
      have a2 := hp' h0
      linarith
    · have a1 := h3 h0
      have a2 := hp' h0
      change 0 < neckLen (parAt x (D.c n)) - p.1
      linarith
    · have a1 := (le_max_right S 0).trans_lt hp
      change neckLen (parAt x (D.c n)) - p.1 < neckLen (parAt x (D.c n))
      linarith
  lim := h.lim.mono_const (le_max_left _ _) (le_max_left _ _)
  shift := by simpa only [add_sub_add_right_eq_sub] using h.shift
  angle := h.angle
  point := h.point

/-- The points of a neck are not removed and not special, and lie in the component of the node. -/
theorem neck_node (y : nodalPts D.X) (n : ℕ) {z : ℂ} (h1 : ‖parAt y.1 (D.c n)‖ < ‖z‖) (h2 : ‖z‖ < 1) :
    (D.𝒟.chart y).symm z ∈ D.𝒟.dom (D.c n) ∧ (D.𝒟.chart y).symm z ∉ D.X.special ∧ (D.𝒟.chart y).symm z ∈ connectedComponent y.1 := by
  rw [parAt_of_eq y.1 _ rfl] at h1
  have h3 : (D.𝒟.chart y).symm z ∈ D.𝒟.cdisk y 1 := SmallDiskStructure.pt_mem_cdisk h2.le h2.le
  refine ⟨SmallDiskStructure.pt_mem_dom h1 h2.le, ?_, (SmallDiskStructure.isPreconnected_cdisk y).subset_connectedComponent (SmallDiskStructure.self_mem_cdisk y zero_le_one) h3⟩
  rintro (⟨i, hi⟩ | h)
  · exact SmallDiskStructure.marked_not_mem y i (hi ▸ h3)
  · have h4 := SmallDiskStructure.eq_of_mem h3 (SmallDiskStructure.self_mem_cdisk (𝒟 := D.𝒟) ⟨_, h⟩ zero_le_one)
    have h5 : D.𝒟.chart y ((D.𝒟.chart y).symm z) = 0 := by
      have h6 := D.𝒟.zero y
      rwa [show y.1 = (D.𝒟.chart y).symm z from congrArg Subtype.val h4] at h6
    rw [show D.𝒟.chart y ((D.𝒟.chart y).symm z) = z from SmallDiskStructure.chart_pt h2.le] at h5
    rw [h5, norm_zero] at h1
    exact absurd h1 (not_lt.2 (norm_nonneg _))

/-- The points of a punctured disc at a marked point. -/
theorem neck_marked {i : Fin M} {χ : OpenPartialHomeomorph D.X.S ℂ} (hχ : AttachDisk D.𝒟 (D.X.marked i) χ) (n : ℕ) {z : ℂ} (h1 : ‖parAt (D.X.marked i) (D.c n)‖ < ‖z‖) (h2 : ‖z‖ < 1) :
    χ.symm z ∈ D.𝒟.dom (D.c n) ∧ χ.symm z ∉ D.X.special ∧ χ.symm z ∈ connectedComponent (D.X.marked i) := by
  have h0 : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)
  have hz : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 h2.le
  have h3 : χ.symm z ∈ χ.symm '' closedBall 0 1 := mem_image_of_mem _ hz
  have hn : ∀ y : nodalPts D.X, y.1 ≠ D.X.marked i := fun y h => GWMemoir.General.marked_not_mem_nodalPts (X := D.X) i (h ▸ y.2)
  refine ⟨SmallDiskStructure.mem_dom_of_not_mem fun y hy => disjoint_left.1 (hχ.disjoint y (hn y)) (SmallDiskStructure.disk_subset_cdisk _ _ hy) h3, ?_, ?_⟩
  · rintro (⟨i', hi'⟩ | h)
    · by_cases h4 : D.X.marked i' = D.X.marked i
      · have h5 := hχ.zero
        rw [← h4, hi', χ.right_inv (hχ.target hz)] at h5
        exact h0 h5
      · exact hχ.marked i' h4 (hi' ▸ h3)
    · exact disjoint_left.1 (hχ.disjoint ⟨_, h⟩ (hn _)) (SmallDiskStructure.self_mem_cdisk (𝒟 := D.𝒟) ⟨_, h⟩ zero_le_one) h3
  · have h5 : IsPreconnected (χ.symm '' closedBall 0 1) := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (χ.continuousOn_symm.mono hχ.target)
    exact h5.subset_connectedComponent ⟨0, mem_closedBall_self zero_le_one, hχ.symm_zero⟩ h3

/-- **The numbers of the angles** do not change if the charts are composed with an automorphism which preserves the points and the rays. -/
theorem angleNum_trans {Z : NodalSurface M} {S : Set (E2 × E2)} (A : Z.Iso Z) {φ φ' : OpenPartialHomeomorph Z.S ℂ} (hφ : HolChart Z.j φ) (hφ' : HolChart Z.j φ') {x y : Z.S} (hx : x ∈ φ.source) (hy : y ∈ φ'.source) (hAx : A.φ x = x) (hAy : A.φ y = y)
    (hx' : ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A.φ x : E2 →L[ℝ] E2) v = ρ • v) (hy' : ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A.φ y : E2 →L[ℝ] E2) v = ρ • v) {r : Circle}
    (h : AngleNum (NodedSurface.ofNodal Z) S (A.φ.toHomeomorph.toOpenPartialHomeomorph.trans φ) (A.φ.toHomeomorph.toOpenPartialHomeomorph.trans φ') x y r) : AngleNum (NodedSurface.ofNodal Z) S φ φ' x y r := by
  have key : ∀ (ψ : OpenPartialHomeomorph Z.S ℂ), HolChart Z.j ψ → ∀ z, z ∈ ψ.source → A.φ z = z → ∀ ρ : ℝ, (∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A.φ z : E2 →L[ℝ] E2) v = ρ • v) → ∀ v : E2,
      (NodedSurface.ofNodal Z).dφ (A.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ) z v = (ρ : ℂ) * (NodedSurface.ofNodal Z).dφ ψ z v := fun ψ hψ z hz hAz ρ hρ v => by
    have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (A.φ z) := by rw [hAz]; exact (hψ.smooth z hz).mdifferentiableAt (by simp)
    have h2 := (mfderiv_comp z h1 (A.mdifferentiableAt z))
    have h3 : (NodedSurface.ofNodal Z).dφ (A.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ) z v = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (A.φ z) : E2 →L[ℝ] ℂ) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A.φ z : E2 →L[ℝ] E2) v) := congrArg (fun T : E2 →L[ℝ] ℂ => T v) h2
    have h5 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (A.φ z) : E2 →L[ℝ] ℂ) (ρ • v) = ρ • (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (A.φ z) : E2 →L[ℝ] ℂ) v := ContinuousLinearMap.map_smul _ ρ v
    rw [h3, hρ, h5]
    refine (Complex.real_smul (x := ρ) (z := (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (A.φ z) : E2 →L[ℝ] ℂ) v)).trans (congrArg ((ρ : ℂ) * ·) ?_)
    have h4 : ∀ w, w = z → (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ w : E2 →L[ℝ] ℂ) v = (NodedSurface.ofNodal Z).dφ ψ z v := by rintro w rfl; rfl
    exact h4 _ hAz
  obtain ⟨ρ, hρ, h1⟩ := hx'
  obtain ⟨ρ', hρ', h2⟩ := hy'
  have hc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hc' : (ρ' : ℂ) ≠ 0 := by exact_mod_cast hρ'.ne'
  intro v w
  rw [h v w, key φ hφ x hx hAx ρ h1 v, key φ' hφ' y hy hAy ρ' h2 w]
  constructor
  · rintro ⟨t, ht, e⟩
    refine ⟨t / (ρ * ρ'), by positivity, ?_⟩
    push_cast
    rw [div_mul_eq_mul_div, ← e]; field_simp
  · rintro ⟨t, ht, e⟩
    refine ⟨ρ * ρ' * t, by positivity, ?_⟩
    push_cast
    rw [mul_mul_mul_comm, e]; ring

/-! ## 5. The shifts can be changed -/

/-- **The shifts of the trivial cylinders can be changed**, [BEHWZ], 10.2.4, if the rate at the points of kind `none` is positive. -/
theorem translatesExist {rate : EndKind H → ℝ} (hr : 0 < rate none) : TranslatesExist J Φ rate := by
  intro M Y _ _ B ν hB hν hνc D σ a₀ u₀ κ c₀ m₀ ϑ₀ q₀ χ κm cm mm qm hL hN hK hχ hcyl s hs hs0
  classical
  set G : Set D.X.S := {x | IsLimitCyl H D.X a₀ u₀ x} with hG
  have hGc : ∀ x ∈ G, connectedComponent x ⊆ G := fun x hx y hy => by
    have h1 := connectedComponent_eq hy
    simp only [hG, mem_setOf_eq, IsLimitCyl] at hx ⊢
    rwa [← h1]
  have hGn : ∀ x ∈ G, ∃ y ∈ connectedComponent x, y ∉ nodalPts D.X := fun x hx => by
    obtain ⟨y, h1, h2⟩ := exists_notMem_special D.X x
    exact ⟨y, h1, fun h => h2 (Or.inr h)⟩
  have hG0 : ∀ y : nodalPts D.X, y.1 ∈ G → ∀ n, (D.c n).at' y = 0 := fun y hy => by
    obtain ⟨x, h1, h2⟩ := hGn _ hy
    exact (hcyl x h2 (hGc _ hy h1)).2 y (by rw [← connectedComponent_eq h1]; exact mem_connectedComponent)
  have hGv : ∀ n, ∀ x ∈ G, (B n).IsVertCyl (D.toY n x) := fun n x hx => by
    obtain ⟨y, h1, h2⟩ := hGn x hx
    refine ((hcyl y h2 (hGc x hx h1)).1 n).congr ?_
    have h3 := (component_of_mem (n := n) hGc (fun y hy => hG0 y hy n) hx).2 ▸ mem_image_of_mem (D.toY n) h1
    exact connectedComponent_eq h3
  have hG2 : ∀ x ∈ G, ∃ w w', w ≠ w' ∧ D.X.special ∩ connectedComponent x = {w, w'} := fun x hx => by
    obtain ⟨-, z, z', h1, φ, φ', h2, -⟩ := id hx
    refine ⟨z, z', fun h => ?_, by rw [← h1]; exact congrArg (· ∩ connectedComponent x) (union_comm _ _)⟩
    have h3 : z ∈ φ.source := h2.pos.1
    rw [h2.source] at h3
    exact h3.2 h
  -- the kinds at the trivial cylinders
  have hkn : ∀ y : nodalPts D.X, κ y = none → y.1 ∉ G := fun y hy hyG => by
    obtain ⟨S, C, c, m, q, hf⟩ := hN.form y
    have h1 : DecaysOn S C (rate none) False 0 fun p => neckRead Φ a₀ u₀ (D.𝒟.chart y).symm p - neckModel Φ (κ y) (c₀ y) (m₀ y) (q₀ y) p := by
      have := hf.lim; rwa [show rate (κ y) = rate none by rw [hy]] at this
    exact kind_ne_none hyG (Or.inl y.2) mem_connectedComponent (D.𝒟.isHolChart y) hr h1 hy
  have hkm : ∀ i, κm i = none → D.X.marked i ∉ G := fun i hi hiG => by
    obtain ⟨S, C, c, m, q, hf⟩ := hK.form i
    have h1 : DecaysOn S C (rate none) False 0 fun p => neckRead Φ a₀ u₀ (χ i).symm p - neckModel Φ (κm i) (cm i) (mm i) (qm i) p := by
      have := hf.lim; rwa [show rate (κm i) = rate none by rw [hi]] at this
    exact kind_ne_none hiG (Or.inr ⟨i, rfl⟩) mem_connectedComponent ⟨(hχ.disc i).mem, (hχ.disc i).zero, fun y hy => ⟨((hχ.disc i).hol.smooth y hy).mdifferentiableAt (by simp), (hχ.disc i).hol.holo y hy⟩⟩ hr h1 hi
  have hgood : ∀ᶠ n in atTop, ∀ i, D.X.marked i ∈ G → (Y n).marked i ∈ (B n).special := eventually_all.2 fun i => by
    rcases h1 : κm i with - | ⟨P, b⟩
    · exact Eventually.of_forall fun n h => absurd h (hkm i h1)
    · refine (hK.punct i P b h1).mono fun n h _ => ?_
      cases b
      · exact Or.inl (Or.inl (Or.inl h.2))
      · exact Or.inl (Or.inr h.2)
  have hsG : ∀ n, ∀ x ∉ G, s n x = 0 := fun n x hx => hs0 n x hx
  -- the automorphisms
  have hex : ∀ n, ∃ A : (Y n).Iso (Y n), (∀ y, A.φ y ∈ connectedComponent y) ∧ (∀ y ∈ (Y n).special, A.φ y = y ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A.φ y : E2 →L[ℝ] E2) v = ρ • v) ∧ (∀ p ∈ D.𝒟.dom (D.c n), p ∉ G → A.φ (D.toY n p) = D.toY n p) ∧
      ((∀ i, D.X.marked i ∈ G → (Y n).marked i ∈ (B n).special) → ∀ p ∈ D.𝒟.dom (D.c n), p ∉ D.X.special → (B n).a (A.φ (D.toY n p)) = (B n).a (D.toY n p) + s n p ∧ (B n).u (A.φ (D.toY n p)) = (B n).u (D.toY n p)) := fun n => by
    by_cases h : ∀ i, D.X.marked i ∈ G → (Y n).marked i ∈ (B n).special
    · obtain ⟨A, h1, h2, h3, h4⟩ := exists_translate (D := D) (n := n) (B := B n) hGc (fun y hy => hG0 y hy n) (hGv n) hG2 h (hs n) (hsG n)
      exact ⟨A, h1, h2, h4, fun _ => h3⟩
    · refine ⟨NodalSurface.Iso.refl _, fun y => mem_connectedComponent, fun y _ => ⟨rfl, 1, one_pos, fun v => ?_⟩, fun _ _ _ => rfl, fun h' => absurd h' h⟩
      have e : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : (Y n).S → (Y n).S) y : E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 := mfderiv_id
      rw [one_smul]
      exact congrArg (fun T : E2 →L[ℝ] E2 => T v) e
  choose A hA1 hA2 hA3 hA4 using hex
  have hsc : ∀ n x y, y ∈ connectedComponent x → s n y = s n x := fun n x y hy => (hs n).apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent
  have hpar : ∀ i, ∀ n, parAt (D.X.marked i) (D.c n) = 0 := fun i n => parAt_of_notMem (GWMemoir.General.marked_not_mem_nodalPts i) _
  have hGcomp : ∀ x y, y ∈ connectedComponent x → y ∈ G → x ∈ G := fun x y hy hyG => hGc y hyG (by rw [← connectedComponent_eq hy]; exact mem_connectedComponent)
  -- necks at a component which is a trivial cylinder have no area
  have hneck : ∀ (x : D.X.S) (χ' : OpenPartialHomeomorph D.X.S ℂ), (∀ n (z : ℂ), ‖parAt x (D.c n)‖ < ‖z‖ → ‖z‖ < 1 → χ'.symm z ∈ D.𝒟.dom (D.c n) ∧ χ'.symm z ∉ D.X.special ∧ χ'.symm z ∈ connectedComponent x) →
      NoLossAt D ν x χ' → NoLossAt (D.transAut A) ν x χ' := fun x χ' h1 h2 => by
    by_cases hx : x ∈ G
    · refine LimMass.zero_of fun c hc => ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
      refine (measure_mono_null ?_ (hνc n _ (hGv n x hx))).trans_lt hc
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨h3, -, h4⟩ := h1 n z (by have h := hz.1; rw [div_one] at h; exact h) hz.2
      have h5 := (component_of_mem (n := n) hGc (fun y hy => hG0 y hy n) hx).2 ▸ mem_image_of_mem (D.toY n) h4
      rw [connectedComponent_eq h5]
      exact hA1 n _
    · refine h2.of_subset (D' := D.transAut A) fun n ρ hρ hρ1 => ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz1 : ‖parAt x (D.c n)‖ < ‖z‖ := (le_div_self (norm_nonneg _) hρ hρ1).trans_lt hz.1
      obtain ⟨h3, -, h4⟩ := h1 n z hz1 (hz.2.trans_le hρ1)
      exact ⟨z, hz, (hA3 n _ h3 fun h => hx (hGcomp _ _ h4 h)).symm⟩
  -- the forms
  have hform : ∀ (x : D.X.S) (χ' : OpenPartialHomeomorph D.X.S ℂ), (∀ n (z : ℂ), ‖parAt x (D.c n)‖ < ‖z‖ → ‖z‖ < 1 → χ'.symm z ∈ D.𝒟.dom (D.c n) ∧ χ'.symm z ∉ D.X.special ∧ χ'.symm z ∈ connectedComponent x) →
      ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, 0 < p.1 → (parAt x (D.c n) ≠ 0 → p.1 < neckLen (parAt x (D.c n))) →
        (B n).a ((A n).φ (D.toY n (χ'.symm (expPolar p)))) = (B n).a (D.toY n (χ'.symm (expPolar p))) + s n x ∧ (B n).u ((A n).φ (D.toY n (χ'.symm (expPolar p)))) = (B n).u (D.toY n (χ'.symm (expPolar p))) := fun x χ' h1 => by
    filter_upwards [hgood] with n hn p hp hp'
    obtain ⟨e1, e2⟩ := norm_expPolar_neck hp hp'
    obtain ⟨h3, h4, h5⟩ := h1 n _ e1 e2
    have h6 := hA4 n hn _ h3 h4
    rw [hsc n x _ h5] at h6
    exact h6
  have hfix : ∀ y : nodalPts D.X, ∀ n, (D.c n).at' y = 0 → D.toY n y.1 ∈ (Y n).special := fun y n h =>
    Or.inr ((GluedPresentation.toY_mem_nodalPts_iff (P := D.presentation) ((SmallDiskStructure.nodal_mem_dom_iff y).2 h)).2 y.2)
  have hfixe : ∀ y : nodalPts D.X, ∀ n, (D.c n).at' y = 0 → (D.transAut A).toY n y.1 = D.toY n y.1 := fun y n h => (hA2 n _ (hfix y n h)).1
  have hpt : ∀ (y : nodalPts D.X) n, (D.c n).at' (partner y) = (D.c n).at' y := fun y n => PlumbingPar.at_partner _ y
  have hkp : ∀ y : nodalPts D.X, κ y = none → κ (partner y) = none := fun y h => by rw [hN.kind, h]; rfl
  have hfl : ∀ n x, (B n).floor ((A n).φ x) = (B n).floor x := fun n x => (hB n).floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent (hA1 n x) mem_connectedComponent
  refine ⟨A, hfl, fun n x => ⟨fun h => h.congr (connectedComponent_eq (hA1 n x)), fun h => h.congr (connectedComponent_eq (hA1 n x)).symm⟩, ?_, ?_, ?_⟩
  · -- limit data
    have hev : ∀ p, p ∉ nodalPts D.X → p ∉ range D.X.marked → ∀ᶠ z : ℕ × D.X.S in atTop ×ˢ 𝓝 p, (B z.1).a ((A z.1).φ (D.toY z.1 z.2)) = (B z.1).a (D.toY z.1 z.2) + s z.1 z.2 ∧ (B z.1).u ((A z.1).φ (D.toY z.1 z.2)) = (B z.1).u (D.toY z.1 z.2) := fun p h1 h2 => by
      have h3 : ∀ᶠ q in 𝓝 p, q ∉ D.X.special := (finite_special D.X).isClosed.isOpen_compl.mem_nhds fun h => h.elim h2 h1
      filter_upwards [D.eventually_mem_dom h1, tendsto_fst.eventually hgood, tendsto_snd.eventually h3] with z e1 e2 e3 using hA4 z.1 e2 _ e1 e3
    refine ⟨fun n => (hL.shift n).add (hs n), fun p h1 h2 => (hL.conv_a p h1 h2).congr ?_ EventuallyEq.rfl, fun p h1 h2 => (hL.conv_u p h1 h2).congr ?_ EventuallyEq.rfl, ⟨fun y => ?_, fun i χ' hχ' => ?_⟩⟩
    · exact (hev p h1 h2).mono fun z hz => by
        change (B z.1).a ((A z.1).φ (D.toY z.1 z.2)) - (σ z.1 z.2 + s z.1 z.2) = _
        rw [hz.1]; ring
    · exact (hev p h1 h2).mono fun z hz => hz.2
    · exact hneck y.1 _ (fun n z => neck_node y n) (hL.necks.node y)
    · exact hneck _ _ (fun n z => neck_marked hχ' n) (hL.necks.marked i χ' hχ')
  · -- the nodal points
    refine
      { par := hN.par
        form := fun y => ?_
        kind := hN.kind
        angle_eq := hN.angle_eq
        angle := hN.angle
        point := hN.point
        shift := fun y hy => ?_
        dir := hN.dir
        node := fun y hy hk => (hN.node y hy hk).mono fun n h => by rw [hfixe y n (hy n)]; exact h
        iface := fun y hy P b hk => (hN.iface y hy P b hk).mono fun n h => by
          have e1 := hfixe y n (hy n)
          have e2 := hfixe (partner (X := D.X) y) n ((hpt y n).trans (hy n))
          change (B n).orbit ((D.transAut A).toY n y.1) = some P ∧ (if b then (B n).IsIface ((D.transAut A).toY n y.1) ((D.transAut A).toY n (partner (X := D.X) y).1) else (B n).IsIface ((D.transAut A).toY n (partner (X := D.X) y).1) ((D.transAut A).toY n y.1))
          rw [e1, e2]; exact h
        angleNum := fun y hy P hk => ?_ }
    · obtain ⟨S, C, c, m, q, hf⟩ := hN.form y
      refine ⟨_, _, _, _, _, hf.translate ?_ A (hform y.1 _ fun n z => neck_node y n)⟩
      have h1 := (D.c_lim y).norm
      rw [norm_zero] at h1
      exact h1.congr fun n => congrArg norm (parAt_of_eq y.1 (D.c n) rfl).symm
    · have h1 : y.1 ∉ G := fun h => hy.elim (fun h' => h' 0 (hG0 y h 0)) fun h' => hkn y h' h
      have h2 : (partner (X := D.X) y).1 ∉ G := fun h => hy.elim (fun h' => h' 0 ((hpt y 0).symm.trans (hG0 _ h 0))) fun h' => hkn (partner (X := D.X) y) (hkp y h') h
      refine (hN.shift y hy).congr fun n => ?_
      change _ = σ n (partner (X := D.X) y).1 + s n (partner (X := D.X) y).1 - (σ n y.1 + s n y.1) - _
      rw [hsG n _ h1, hsG n _ h2, add_zero, add_zero]
      rfl
    · obtain ⟨r, hr1, hr2⟩ := hN.angleNum y hy P hk
      have hy' : ∀ n, (D.c n).at' (partner (X := D.X) y) = 0 := fun n => (hpt y n).trans (hy n)
      refine ⟨r, hr1, hr2.mono fun n h φ φ' h1 h1' h2 h2' h3 h3' => ?_⟩
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have key : ∀ (w : nodalPts D.X) (ψ : OpenPartialHomeomorph (Y n).S ℂ), (D.c n).at' w = 0 → HolChart (Y n).j ψ → ball 0 1 ⊆ ψ.target → (∀ z ∈ ball (0 : ℂ) 1, ψ.symm z = (D.transAut A).toY n ((D.𝒟.chart w).symm z)) →
          D.toY n w.1 ∈ ψ.source ∧ HolChart (Y n).j ((A n).φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ) ∧ ball 0 1 ⊆ ((A n).φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ).target ∧
          ∀ z ∈ ball (0 : ℂ) 1, ((A n).φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ).symm z = D.toY n ((D.𝒟.chart w).symm z) := fun w ψ hw e1 e2 e3 => by
        refine ⟨?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
        · have e4 := ψ.map_target (e2 h0)
          have e5 : (D.𝒟.chart w).symm 0 = w.1 := by rw [← D.𝒟.zero w, (D.𝒟.chart w).left_inv (D.𝒟.mem w)]
          have e6 : ψ.symm 0 = D.toY n w.1 := by rw [e3 0 h0, e5]; exact hfixe w n hw
          rwa [e6] at e4
        · have e4 := iso_holChart (A n) (ψ := ψ) ⟨e1.smooth, e1.smooth_symm, e1.holo⟩
          exact ⟨e4.smooth, e4.smooth_symm, e4.holo⟩
        · rw [OpenPartialHomeomorph.trans_target]; exact ⟨e2 hz, mem_univ _⟩
        · have e4 : ((A n).φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ).symm z = (A n).φ.symm (ψ.symm z) := rfl
          rw [e4, e3 z hz]
          exact (A n).φ.symm_apply_apply _
      obtain ⟨k1, k2, k3, k4⟩ := key y φ (hy n) h1 h2 h3
      obtain ⟨k1', k2', k3', k4'⟩ := key (partner (X := D.X) y) φ' (hy' n) h1' h2' h3'
      have h5 := h _ _ k2 k2' k3 k3' k4 k4'
      have h6 := hA2 n _ (hfix y n (hy n))
      have h6' := hA2 n _ (hfix (partner (X := D.X) y) n (hy' n))
      have h7 := angleNum_trans (A n) h1 h1' k1 k1' h6.1 h6'.1 h6.2 h6'.2 h5
      have h8 := hfixe y n (hy n)
      have h8' := hfixe (partner (X := D.X) y) n (hy' n)
      change AngleNum (NodedSurface.ofNodal (Y n)) ((B n).angle ((D.transAut A).toY n y.1) ((D.transAut A).toY n (partner (X := D.X) y).1)) φ φ' ((D.transAut A).toY n y.1) ((D.transAut A).toY n (partner (X := D.X) y).1) (r n)
      rw [h8, h8']; exact h7
  · -- the marked points
    refine ⟨fun i => ?_, hK.smooth, hK.punct⟩
    obtain ⟨S, C, c, m, q, hf⟩ := hK.form i
    refine ⟨_, _, _, _, _, hf.translate ?_ A (hform _ _ fun n z => neck_marked (hχ.disc i) n)⟩
    simp only [hpar, norm_zero]; exact tendsto_const_nhds

end SFT.Compactness
