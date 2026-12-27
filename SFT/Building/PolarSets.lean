import SFT.Building.PubLim

/-!
# Neighbourhoods of circles and points which are limits along rays

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.4 and 4.5.  A map `φ` is defined off a finite set `D`; at each point of `D` it has limits along the rays, which
depend continuously on the direction.

* `RayLim.isCompact`, `RayLim.isPreconnected`: the image of a punctured disc together with the limits.
* `isClosed_rayImage`, `isOpen_rayImage`: the image of a closed or open set together with the limits is closed or open.
* `subset_of_frontier`: a connected set which meets `S` and does not meet the frontier of `S` is contained in `S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric

noncomputable section

namespace SFT

/-- A connected set which meets the open set `S`, but no other point of its closure, is contained in `S`. -/
theorem subset_of_frontier {T : Type} [TopologicalSpace T] {A S : Set T} (hA : IsPreconnected A) (hS : IsOpen S) (hd : ∀ p ∈ closure S, p ∉ S → p ∉ A) (hne : (A ∩ S).Nonempty) : A ⊆ S := by
  refine hA.subset_left_of_subset_union hS isClosed_closure.isOpen_compl (disjoint_left.2 fun p hp hp' => hp' (subset_closure hp)) (fun p hp => ?_) hne
  by_cases h : p ∈ S
  · exact Or.inl h
  · exact Or.inr fun h' => hd p h' h hp

/-! ## 1. One point -/

section One

variable {T : Type} [TopologicalSpace T] {f : ℂ → T} {q : Circle → T} {R : ℝ}

open Classical in
/-- The map in polar coordinates, with the limits at `ρ = 0`. -/
def polarExt (f : ℂ → T) (q : Circle → T) (p : ℝ × Circle) : T := if p.1 = 0 then q p.2 else f ((p.1 : ℂ) * (p.2 : ℂ))

theorem RayLim.continuousOn (h : RayLim f q) (hq : Continuous q) (hf : ContinuousOn f {z | 0 < ‖z‖ ∧ ‖z‖ < R}) : ContinuousOn (polarExt f q) (Ico 0 R ×ˢ univ) := by
  rintro ⟨ρ, θ⟩ ⟨⟨h0, h1⟩, -⟩
  have hn : ∀ p : ℝ × Circle, 0 ≤ p.1 → ‖(p.1 : ℂ) * (p.2 : ℂ)‖ = p.1 := fun p hp => by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hp]
  have hc : Continuous fun p : ℝ × Circle => (p.1 : ℂ) * (p.2 : ℂ) := by fun_prop
  rcases h0.eq_or_lt with h0 | h0
  · obtain rfl : (0 : ℝ) = ρ := h0
    rw [ContinuousWithinAt, show polarExt f q (0, θ) = q θ from if_pos rfl]
    have e : 𝓝[Ico 0 R ×ˢ univ] ((0 : ℝ), θ) ≤ 𝓝[{p : ℝ × Circle | p.1 = 0}] (0, θ) ⊔ 𝓝[Ioi 0 ×ˢ univ] (0, θ) := by
      rw [← nhdsWithin_union]
      refine nhdsWithin_mono _ ?_
      rintro ⟨s, t⟩ ⟨⟨h2, -⟩, -⟩
      rcases h2.eq_or_lt with h2 | h2
      · exact Or.inl h2.symm
      · exact Or.inr ⟨h2, trivial⟩
    refine Tendsto.mono_left (tendsto_sup.2 ⟨?_, ?_⟩) e
    · refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun p hp => (if_pos hp).symm) ?_
      exact ((hq.comp continuous_snd).tendsto (0, θ)).mono_left nhdsWithin_le_nhds
    · refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun p hp => (if_neg (ne_of_gt hp.1)).symm) ?_
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]; exact h θ
  · have h2 : ∀ᶠ p : ℝ × Circle in 𝓝 (ρ, θ), 0 < p.1 ∧ p.1 < R := (continuous_fst.tendsto (ρ, θ)).eventually ((lt_mem_nhds h0).and (gt_mem_nhds h1))
    have h3 : ContinuousAt f ((ρ : ℂ) * (θ : ℂ)) := by
      refine hf.continuousAt (IsOpen.mem_nhds ?_ ?_)
      · exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      · have := hn (ρ, θ) h0.le
        exact ⟨this.symm ▸ h0, this.symm ▸ h1⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h4 : ContinuousAt (fun p : ℝ × Circle => f ((p.1 : ℂ) * (p.2 : ℂ))) (ρ, θ) := ContinuousAt.comp (g := f) h3 hc.continuousAt
    exact h4.congr (h2.mono fun p hp => (if_neg hp.1.ne').symm)

theorem polarExt_image {I : Set ℝ} (h0 : (0 : ℝ) ∈ I) (hI : I ⊆ Ici 0) : polarExt f q '' (I ×ˢ univ) = f '' {z | 0 < ‖z‖ ∧ ‖z‖ ∈ I} ∪ range q := by
  ext t; constructor
  · rintro ⟨⟨ρ, θ⟩, ⟨h1, -⟩, rfl⟩
    by_cases h : ρ = 0
    · exact Or.inr ⟨θ, (if_pos h).symm⟩
    · have h2 : ‖(ρ : ℂ) * (θ : ℂ)‖ = ρ := by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hI h1)]
      exact Or.inl ⟨(ρ : ℂ) * θ, ⟨h2.symm ▸ lt_of_le_of_ne (hI h1) (Ne.symm h), h2.symm ▸ h1⟩, (if_neg h).symm⟩
  · rintro (⟨z, ⟨h1, h2⟩, rfl⟩ | ⟨θ, rfl⟩)
    · have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
      refine ⟨(‖z‖, ⟨z / ‖z‖, by
        rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self h1.ne']⟩), ⟨h2, trivial⟩, ?_⟩
      rw [polarExt, if_neg h1.ne']; congr 1; exact mul_div_cancel₀ z hz
    · exact ⟨(0, θ), ⟨h0, trivial⟩, if_pos rfl⟩

theorem RayLim.isCompact (h : RayLim f q) (hq : Continuous q) (hf : ContinuousOn f {z | 0 < ‖z‖ ∧ ‖z‖ < R}) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < R) : IsCompact (f '' {z | 0 < ‖z‖ ∧ ‖z‖ ≤ κ} ∪ range q) := by
  have h2 := (isCompact_Icc.prod (isCompact_univ (X := Circle))).image_of_continuousOn ((h.continuousOn hq hf).mono (prod_mono (Icc_subset_Ico_right h1) le_rfl))
  rw [polarExt_image (left_mem_Icc.2 h0) (fun _ h => h.1)] at h2
  have e : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ κ} = {z | 0 < ‖z‖ ∧ ‖z‖ ∈ Icc 0 κ} := Set.ext fun z => ⟨fun h => ⟨h.1, h.1.le, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [e]; exact h2

theorem RayLim.isPreconnected (h : RayLim f q) (hq : Continuous q) (hf : ContinuousOn f {z | 0 < ‖z‖ ∧ ‖z‖ < R}) {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ R) : IsPreconnected (f '' {z | 0 < ‖z‖ ∧ ‖z‖ < κ} ∪ range q) := by
  have hc : IsPreconnected (univ : Set Circle) := by
    have : range Circle.exp = univ := Circle.exp_surjective.range_eq
    rw [← this]; exact isPreconnected_range Circle.exp.continuous
  have h2 := (isPreconnected_Ico.prod hc).image _ ((h.continuousOn hq hf).mono (prod_mono (Ico_subset_Ico_right h1) le_rfl))
  rw [polarExt_image (left_mem_Ico.2 h0) (fun _ h => h.1)] at h2
  have e : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < κ} = {z | 0 < ‖z‖ ∧ ‖z‖ ∈ Ico 0 κ} := Set.ext fun z => ⟨fun h => ⟨h.1, h.1.le, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [e]; exact h2

/-- Limits along rays in the coordinate `l z`. -/
theorem RayLim.scale (h : RayLim f q) {l : ℝ} (hl : 0 < l) : RayLim (fun z => f (z / l)) q := fun θ => by
  have h1 : Tendsto (fun p : ℝ × Circle => (p.1 / l, p.2)) (𝓝[>] 0 ×ˢ 𝓝 θ) (𝓝[>] 0 ×ˢ 𝓝 θ) := by
    have h2 : Tendsto (fun x : ℝ => x / l) (𝓝[>] 0) (𝓝[>] 0) := by
     refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx => div_pos hx hl⟩
     have h2 : Tendsto (fun x : ℝ => x / l) (𝓝 0) (𝓝 (0 / l)) := tendsto_id.div_const l
     rw [zero_div] at h2; exact h2.mono_left nhdsWithin_le_nhds
    exact (h2.comp tendsto_fst).prodMk tendsto_snd
  refine ((h θ).comp h1).congr fun p => ?_
  simp only [comp_apply]; congr 1; push_cast; ring

theorem RayLim.unique [T2Space T] {q' : Circle → T} (h : RayLim f q) (h' : RayLim f q') : q = q' := funext fun θ => tendsto_nhds_unique (h θ) (h' θ)

end One

/-! ## 2. All points -/

section All

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [CompactSpace X] [T2Space X] [T2Space Z] {φ : X → Z} {D : Set X} {χ : X → OpenPartialHomeomorph X ℂ} {q : X → Circle → Z}

theorem isClosed_rayImage (hD : D.Finite) (hφ : ContinuousOn φ Dᶜ) (hχ : ∀ x ∈ D, x ∈ (χ x).source ∧ χ x x = 0) (hq : ∀ x ∈ D, Continuous (q x)) (hl : ∀ x ∈ D, RayLim (fun z => φ ((χ x).symm z)) (q x)) {K : Set X} (hK : IsClosed K)
    (hKD : ∀ x ∈ D, x ∈ K → K ∈ 𝓝 x) : IsClosed (φ '' (K \ D) ∪ ⋃ x ∈ D ∩ K, range (q x)) := by
  have key : ∀ x ∈ D ∩ K, ∃ κ, 0 < κ ∧ ∀ z, ‖z‖ < κ → z ∈ (χ x).target ∧ (χ x).symm z ∈ K ∧ ((χ x).symm z ∈ D → z = 0) := fun x ⟨hx, hxK⟩ => by
    obtain ⟨hs, h0⟩ := hχ x hx
    have ht : (0 : ℂ) ∈ (χ x).target := h0 ▸ (χ x).map_source hs
    have hx0 : (χ x).symm 0 = x := by rw [← h0]; exact (χ x).left_inv hs
    have h1 : (D \ {x})ᶜ ∈ 𝓝 x := (hD.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ (χ x).target ∧ (χ x).symm z ∈ K ∩ (D \ {x})ᶜ := by
      have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ (χ x).target := (χ x).open_target.mem_nhds ht
      have h4 : K ∩ (D \ {x})ᶜ ∈ 𝓝 ((χ x).symm 0) := by rw [hx0]; exact inter_mem (hKD x hx hxK) h1
      exact h3.and (((χ x).continuousAt_symm ht).eventually h4)
    obtain ⟨κ, hκ, h3⟩ := Metric.nhds_basis_ball.mem_iff.1 h2
    refine ⟨κ, hκ, fun z hz => ?_⟩
    obtain ⟨a1, a2, a3⟩ := h3 (mem_ball_zero_iff.2 hz)
    refine ⟨a1, a2, fun h => ?_⟩
    have h5 : (χ x).symm z = x := by_contra fun h' => a3 ⟨h, h'⟩
    rw [← (χ x).right_inv a1, h5, h0]
  choose! κ hκ hk using key
  have hf : ∀ x ∈ D ∩ K, ContinuousOn (fun z => φ ((χ x).symm z)) {z | 0 < ‖z‖ ∧ ‖z‖ < κ x} := fun x hx =>
    hφ.comp ((χ x).continuousOn_symm.mono fun z hz => (hk x hx z hz.2).1) fun z hz h => norm_pos_iff.1 hz.1 ((hk x hx z hz.2).2.2 h)
  let O : Set X := ⋃ x ∈ D ∩ K, (χ x).symm '' ball 0 (κ x)
  have hO : IsOpen O := isOpen_biUnion fun x hx => (χ x).symm.isOpen_image_of_subset_source isOpen_ball fun z hz => (hk x hx z (mem_ball_zero_iff.1 hz)).1
  have hm : ∀ x ∈ D ∩ K, ∀ z, ‖z‖ < κ x → (χ x).symm z ∈ O := fun x hx z hz => mem_biUnion hx (mem_image_of_mem _ (mem_ball_zero_iff.2 hz))
  have e : φ '' (K \ D) ∪ ⋃ x ∈ D ∩ K, range (q x) = φ '' (K \ O) ∪ (⋃ x ∈ D ∩ K, ((fun z => φ ((χ x).symm z)) '' {z | 0 < ‖z‖ ∧ ‖z‖ ≤ κ x / 2} ∪ range (q x))) ∪ φ '' (K \ ⋃ x ∈ D ∩ K, (χ x).symm '' ball 0 (κ x / 2)) := by
    refine Subset.antisymm ?_ ?_
    · rintro p (⟨y, ⟨hy, hyD⟩, rfl⟩ | hp)
      · by_cases h : y ∈ ⋃ x ∈ D ∩ K, (χ x).symm '' ball 0 (κ x / 2)
        · obtain ⟨x, hx, z, hz, rfl⟩ := mem_iUnion₂.1 h
          refine Or.inl (Or.inr (mem_biUnion hx (Or.inl ⟨z, ⟨norm_pos_iff.2 fun h0 => hyD ?_, (mem_ball_zero_iff.1 hz).le⟩, rfl⟩)))
          rw [h0, ← (hχ x hx.1).2, (χ x).left_inv (hχ x hx.1).1]; exact hx.1
        · exact Or.inr ⟨y, ⟨hy, h⟩, rfl⟩
      · obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 hp
        exact Or.inl (Or.inr (mem_biUnion hx (Or.inr h)))
    · have h0 : ∀ x ∈ D ∩ K, ∀ ε, 0 < ε → x ∈ (χ x).symm '' ball 0 ε := fun x hx ε hε => ⟨0, mem_ball_self hε, by rw [← (hχ x hx.1).2, (χ x).left_inv (hχ x hx.1).1]⟩
      rintro p ((⟨y, ⟨hy, hyO⟩, rfl⟩ | hp) | ⟨y, ⟨hy, hyO⟩, rfl⟩)
      · exact Or.inl ⟨y, ⟨hy, fun h => hyO (mem_biUnion (⟨h, hy⟩ : y ∈ D ∩ K) (h0 y ⟨h, hy⟩ _ (hκ y ⟨h, hy⟩)))⟩, rfl⟩
      · obtain ⟨x, hx, ⟨z, ⟨h1, h2⟩, rfl⟩ | h⟩ := mem_iUnion₂.1 hp
        · have h3 := hk x hx z (by linarith [hκ x hx])
          exact Or.inl ⟨_, ⟨h3.2.1, fun h => norm_pos_iff.1 h1 (h3.2.2 h)⟩, rfl⟩
        · exact Or.inr (mem_biUnion hx h)
      · exact Or.inl ⟨y, ⟨hy, fun h => hyO (mem_biUnion (⟨h, hy⟩ : y ∈ D ∩ K) (h0 y ⟨h, hy⟩ _ (half_pos (hκ y ⟨h, hy⟩))))⟩, rfl⟩
  have hO' : IsOpen (⋃ x ∈ D ∩ K, (χ x).symm '' ball 0 (κ x / 2)) := isOpen_biUnion fun x hx => (χ x).symm.isOpen_image_of_subset_source isOpen_ball fun z hz => (hk x hx z (by linarith [hκ x hx, mem_ball_zero_iff.1 hz])).1
  have hcp : ∀ W : Set X, IsOpen W → (∀ x ∈ D ∩ K, x ∈ W) → IsCompact (φ '' (K \ W)) := fun W hW h =>
    (hK.sdiff hW).isCompact.image_of_continuousOn (hφ.mono fun y hy hyD => hy.2 (h y ⟨hyD, hy.1⟩))
  have h0 : ∀ x ∈ D ∩ K, ∀ ε, 0 < ε → x ∈ (χ x).symm '' ball 0 ε := fun x hx ε hε => ⟨0, mem_ball_self hε, by rw [← (hχ x hx.1).2, (χ x).left_inv (hχ x hx.1).1]⟩
  rw [e]
  refine (IsCompact.union (IsCompact.union (hcp _ hO fun x hx => mem_biUnion hx (h0 x hx _ (hκ x hx))) ?_) (hcp _ hO' fun x hx => mem_biUnion hx (h0 x hx _ (half_pos (hκ x hx))))).isClosed
  exact (hD.subset inter_subset_left).isCompact_biUnion fun x hx => (hl x hx.1).isCompact (hq x hx.1) (hf x hx) (half_pos (hκ x hx)).le (half_lt_self (hκ x hx))

theorem isOpen_rayImage (hD : D.Finite) (hφ : ContinuousOn φ Dᶜ) (hχ : ∀ x ∈ D, x ∈ (χ x).source ∧ χ x x = 0) (hq : ∀ x ∈ D, Continuous (q x)) (hl : ∀ x ∈ D, RayLim (fun z => φ ((χ x).symm z)) (q x)) (hi : InjOn φ Dᶜ)
    (hn : ∀ y ∉ D, ∀ x ∈ D, φ y ∉ range (q x)) (hcov : ∀ p, (∃ y ∉ D, φ y = p) ∨ ∃ x ∈ D, p ∈ range (q x)) {U : Set X} (hU : IsOpen U) (hUD : ∀ x ∈ D, x ∉ U → Uᶜ ∈ 𝓝 x)
    (hd : ∀ x ∈ D, ∀ y ∈ D, x ∈ U → y ∉ U → Disjoint (range (q x)) (range (q y))) : IsOpen (φ '' (U \ D) ∪ ⋃ x ∈ D ∩ U, range (q x)) := by
  rw [← isClosed_compl_iff]
  have h := isClosed_rayImage hD hφ hχ hq hl hU.isClosed_compl hUD
  have e : (φ '' (U \ D) ∪ ⋃ x ∈ D ∩ U, range (q x))ᶜ = φ '' (Uᶜ \ D) ∪ ⋃ x ∈ D ∩ Uᶜ, range (q x) := by
    ext p; constructor
    · intro hp
      rcases hcov p with ⟨y, hy, rfl⟩ | ⟨x, hx, hpx⟩
      · exact Or.inl ⟨y, ⟨fun hyU => hp (Or.inl ⟨y, ⟨hyU, hy⟩, rfl⟩), hy⟩, rfl⟩
      · exact Or.inr (mem_biUnion (⟨hx, fun hxU => hp (Or.inr (mem_biUnion (⟨hx, hxU⟩ : x ∈ D ∩ U) hpx))⟩ : x ∈ D ∩ Uᶜ) hpx)
    · rintro (⟨y, ⟨hyU, hy⟩, rfl⟩ | hp) (⟨y', ⟨hyU', hy'⟩, h'⟩ | hp')
      · exact hyU (hi hy' hy h' ▸ hyU')
      · obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 hp'
        exact hn y hy x hx.1 h
      · obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 hp
        exact hn y' hy' x hx.1 (h' ▸ h)
      · obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 hp
        obtain ⟨x', hx', h'⟩ := mem_iUnion₂.1 hp'
        exact disjoint_left.1 (hd x' hx'.1 x hx.1 hx'.2 hx.2) h' h
  rw [e]; exact h

end All

end SFT
