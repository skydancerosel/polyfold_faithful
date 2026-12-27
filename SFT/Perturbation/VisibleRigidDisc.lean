import Mathlib

/-!
# Injective maps close to the identity on a circle are close to the identity on the disc

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 (perturbations which do not see the ends).

Let `ψ_n : M_n → M'_n` be continuous injective maps, and `π_n : S → M_n`, `π'_n : S → M'_n` maps which are embeddings of an open set `U` of a surface `S`. Isomorphisms of the domains of two buildings which agree up to a large depth
converge to the identity at the points which are not punctures. Here it is shown that they converge at a puncture `p`, too.

* **`exists_tendsto_of_punctured`**: if for all sequences `v_n → v`, `v ∈ U ∖ {p}`, there are `u_n → v` with `ψ_n(π_n(u_n)) = π'_n(v_n)`, then for all sequences `q_n → p` there are `q'_n → p` with `ψ_n(π_n(q_n)) = π'_n(q'_n)`.

The image of a small disc around `p` is connected, contains a point near `p`, and does not meet the image of a circle around `p`.
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace SFT

variable {ι F S : Type} {𝒰 : Ultrafilter ι} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] [TopologicalSpace S] [T2Space S]
  {M M' : ι → Type} [∀ n, TopologicalSpace (M n)] [∀ n, TopologicalSpace (M' n)] [∀ n, T2Space (M' n)]
  {π : ∀ n, S → M n} {π' : ∀ n, S → M' n} {ψ : ∀ n, M n → M' n} {U : Set S} {p : S}

/-- The image of the disc of radius `r / 2` lies in the disc of radius `r`, for large `n`. -/
theorem eventually_image_halfDisc (φ : OpenPartialHomeomorph S F) (hπ : ∀ n, ContinuousOn (π n) U) (hi : ∀ n, InjOn (π n) U) (hπ' : ∀ n, ContinuousOn (π' n) U) (ho : ∀ n, ∀ V ⊆ U, IsOpen V → IsOpen (π' n '' V))
    (hψ : ∀ n, Continuous (ψ n)) (hψi : ∀ n, Function.Injective (ψ n)) (hU : IsOpen U)
    (hb : ∀ v ∈ U, v ≠ p → ∀ w : ι → S, Tendsto w 𝒰 (𝓝 v) → ∃ u : ι → S, Tendsto u 𝒰 (𝓝 v) ∧ ∀ᶠ n in 𝒰, ψ n (π n (u n)) = π' n (w n))
    {r : ℝ} (hr : 0 < r) (hB : closedBall (φ p) r ⊆ φ.target) (hBU : φ.symm '' closedBall (φ p) r ⊆ U) :
    ∀ᶠ n in 𝒰, ∀ u ∈ φ.symm '' closedBall (φ p) (r / 2), ψ n (π n u) ∈ π' n '' (φ.symm '' ball (φ p) r) := by
  classical
  have hsub : ∀ {A : Set F}, A ⊆ closedBall (φ p) r → φ.symm '' A ⊆ U := fun hA => (image_mono hA).trans hBU
  have hcont : ∀ {A : Set F}, A ⊆ closedBall (φ p) r → ContinuousOn φ.symm A := fun hA => φ.continuousOn_symm.mono (hA.trans hB)
  have hval : ∀ {x}, x ∈ closedBall (φ p) r → φ (φ.symm x) = x := fun hx => φ.right_inv (hB hx)
  have h2 : closedBall (φ p) (r / 2) ⊆ closedBall (φ p) r := closedBall_subset_closedBall (by linarith)
  have hcD : IsCompact (φ.symm '' closedBall (φ p) (r / 2)) := (isCompact_closedBall _ _).image_of_continuousOn (hcont h2)
  have hcC : IsCompact (φ.symm '' sphere (φ p) r) := (isCompact_sphere _ _).image_of_continuousOn (hcont sphere_subset_closedBall)
  have hcR : IsCompact (φ.symm '' closedBall (φ p) r) := (isCompact_closedBall _ _).image_of_continuousOn (hcont subset_rfl)
  -- the image does not meet the circle
  have s1 : ∀ᶠ n in 𝒰, ∀ u ∈ φ.symm '' closedBall (φ p) (r / 2), ∀ v ∈ φ.symm '' sphere (φ p) r, ψ n (π n u) ≠ π' n v := by
    by_contra hcon
    have h3 := Ultrafilter.eventually_not.2 hcon
    have h4 : ∀ n, ∃ z : S × S, (¬ ∀ u ∈ φ.symm '' closedBall (φ p) (r / 2), ∀ v ∈ φ.symm '' sphere (φ p) r, ψ n (π n u) ≠ π' n v) →
        z.1 ∈ φ.symm '' closedBall (φ p) (r / 2) ∧ z.2 ∈ φ.symm '' sphere (φ p) r ∧ ψ n (π n z.1) = π' n z.2 := fun n => by
      by_cases h : ∀ u ∈ φ.symm '' closedBall (φ p) (r / 2), ∀ v ∈ φ.symm '' sphere (φ p) r, ψ n (π n u) ≠ π' n v
      · exact ⟨(p, p), fun h' => absurd h h'⟩
      · push Not at h
        obtain ⟨u, hu, v, hv, e⟩ := h
        exact ⟨(u, v), fun _ => ⟨hu, hv, e⟩⟩
    choose z hz using h4
    have h5 := h3.mono fun n h => hz n h
    obtain ⟨v, hv, hlim⟩ := hcC.ultrafilter_le_nhds (𝒰.map fun n => (z n).2) (le_principal_iff.2 (h5.mono fun n h => h.2.1))
    have hlim' : Tendsto (fun n => (z n).2) 𝒰 (𝓝 v) := hlim
    obtain ⟨x, hx, rfl⟩ := hv
    have hxr : ‖x - φ p‖ = r := mem_sphere_iff_norm.1 hx
    have hne : φ.symm x ≠ p := fun h => by
      have h6 := hval (sphere_subset_closedBall hx)
      rw [h] at h6
      rw [← h6, sub_self, norm_zero] at hxr
      exact hr.ne hxr
    have hvU : φ.symm x ∈ U := hsub sphere_subset_closedBall ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hu'⟩ := hb _ hvU hne _ hlim'
    have h7 : ∀ᶠ n in 𝒰, u n ∈ φ.symm '' closedBall (φ p) (r / 2) := by
      filter_upwards [h5, hu', hu.eventually (hU.mem_nhds hvU)] with n a1 a2 a3
      rw [hi n a3 (hsub h2 a1.1) (hψi n (a2.trans a1.2.2.symm))]
      exact a1.1
    obtain ⟨y, hy, he⟩ := hcD.isClosed.mem_of_tendsto hu h7
    have h8 := (hval (h2 hy)).symm.trans ((congrArg φ he).trans (hval (sphere_subset_closedBall hx)))
    rw [h8, mem_closedBall_iff_norm, hxr] at hy
    linarith
  -- one point is mapped into the disc
  obtain ⟨e, he⟩ := exists_norm_eq F (c := r / 4) (by positivity)
  have hv1 : φ p + e ∈ closedBall (φ p) (r / 4) := by rw [mem_closedBall_iff_norm, add_sub_cancel_left, he]
  have hv2 : φ p + e ∈ closedBall (φ p) r := closedBall_subset_closedBall (by linarith) hv1
  have hv3 : φ.symm (φ p + e) ≠ p := fun h => by
    have h6 := hval hv2
    rw [h] at h6
    have h7 : e = 0 := by simpa using h6.symm
    rw [h7, norm_zero] at he
    linarith
  obtain ⟨u, hu, hu'⟩ := hb _ (hBU ⟨_, hv2, rfl⟩) hv3 (fun _ => φ.symm (φ p + e)) tendsto_const_nhds
  have hDo : IsOpen (φ.symm '' ball (φ p) (r / 2)) := φ.symm.isOpen_image_of_subset_source isOpen_ball ((ball_subset_closedBall.trans h2).trans hB)
  have hRo : IsOpen (φ.symm '' ball (φ p) r) := φ.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hB)
  filter_upwards [s1, hu', hu.eventually (hDo.mem_nhds ⟨_, closedBall_subset_ball (by linarith) hv1, rfl⟩)] with n a1 a2 a3
  have c1 : IsPreconnected ((fun u => ψ n (π n u)) '' (φ.symm '' closedBall (φ p) (r / 2))) :=
    (((convex_closedBall (φ p) (r / 2)).isPreconnected).image _ (hcont h2)).image _ ((hψ n).comp_continuousOn ((hπ n).mono (hsub h2)))
  have c2 : IsClosed (π' n '' (φ.symm '' closedBall (φ p) r)) := (hcR.image_of_continuousOn ((hπ' n).mono hBU)).isClosed
  have c3 : IsOpen (π' n '' (φ.symm '' ball (φ p) r)) := ho n _ (hsub ball_subset_closedBall) hRo
  have c4 : (fun u => ψ n (π n u)) '' (φ.symm '' closedBall (φ p) (r / 2)) ⊆ π' n '' (φ.symm '' ball (φ p) r) := by
    refine c1.subset_left_of_subset_union c3 c2.isOpen_compl (disjoint_compl_right_iff_subset.2 (image_mono (image_mono ball_subset_closedBall))) ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      by_cases h : ψ n (π n u) ∈ π' n '' (φ.symm '' closedBall (φ p) r)
      · obtain ⟨_, ⟨x, hx, rfl⟩, h6⟩ := h
        rcases (mem_closedBall.1 hx).lt_or_eq with h7 | h7
        · exact Or.inl ⟨_, ⟨x, h7, rfl⟩, h6⟩
        · exact absurd h6.symm (a1 u hu _ ⟨x, h7, rfl⟩)
      · exact Or.inr h
    · exact ⟨_, ⟨u n, image_mono ball_subset_closedBall a3, rfl⟩, ⟨_, ⟨_, closedBall_subset_ball (by linarith) hv1, rfl⟩, a2.symm⟩⟩
  exact fun u hu => c4 ⟨u, hu, rfl⟩

/-- **Convergence at a puncture**: injective maps which converge to the identity on `U ∖ {p}`, in the sense that the preimages converge, converge at `p`. -/
theorem exists_tendsto_of_punctured (φ : OpenPartialHomeomorph S F) (hπ : ∀ n, ContinuousOn (π n) U) (hi : ∀ n, InjOn (π n) U) (hπ' : ∀ n, ContinuousOn (π' n) U) (hi' : ∀ n, InjOn (π' n) U)
    (ho : ∀ n, ∀ V ⊆ U, IsOpen V → IsOpen (π' n '' V)) (hψ : ∀ n, Continuous (ψ n)) (hψi : ∀ n, Function.Injective (ψ n)) (hU : IsOpen U) (hpU : p ∈ U)
    (hb : ∀ v ∈ U, v ≠ p → ∀ w : ι → S, Tendsto w 𝒰 (𝓝 v) → ∃ u : ι → S, Tendsto u 𝒰 (𝓝 v) ∧ ∀ᶠ n in 𝒰, ψ n (π n (u n)) = π' n (w n))
    (hp : p ∈ φ.source) {q : ι → S} (hq : Tendsto q 𝒰 (𝓝 p)) :
    ∃ q' : ι → S, Tendsto q' 𝒰 (𝓝 p) ∧ ∀ᶠ n in 𝒰, ψ n (π n (q n)) = π' n (q' n) := by
  classical
  -- small discs
  have key : ∀ W ∈ 𝓝 p, ∀ᶠ n in 𝒰, ∃ v ∈ W ∩ U, ψ n (π n (q n)) = π' n v := fun W hW => by
    have h1 : ∀ᶠ x in 𝓝 (φ p), x ∈ φ.target ∧ φ.symm x ∈ W ∩ U := (φ.open_target.eventually_mem (φ.map_source hp)).and
      ((φ.continuousAt_symm (φ.map_source hp)).eventually (by rw [φ.left_inv hp]; exact inter_mem hW (hU.mem_nhds hpU)))
    obtain ⟨r, hr, h2⟩ := nhds_basis_closedBall.eventually_iff.1 h1
    have h3 : φ.symm '' ball (φ p) (r / 2) ∈ 𝓝 p := (φ.symm.isOpen_image_of_subset_source isOpen_ball fun x hx => (h2 (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))).1).mem_nhds
      ⟨φ p, mem_ball_self (by positivity), φ.left_inv hp⟩
    filter_upwards [eventually_image_halfDisc φ hπ hi hπ' ho hψ hψi hU hb hr (fun x hx => (h2 hx).1) (by rintro _ ⟨x, hx, rfl⟩; exact (h2 hx).2.2), hq.eventually h3] with n a1 a2
    obtain ⟨_, ⟨x, hx, rfl⟩, h4⟩ := a1 _ (image_mono ball_subset_closedBall a2)
    exact ⟨_, (h2 (ball_subset_closedBall hx)).2, h4.symm⟩
  let q' : ι → S := fun n => if h : ∃ v ∈ U, ψ n (π n (q n)) = π' n v then h.choose else p
  have hq' : ∀ {n v}, v ∈ U → ψ n (π n (q n)) = π' n v → q' n = v := fun {n v} hv h => by
    have h1 : ∃ v ∈ U, ψ n (π n (q n)) = π' n v := ⟨v, hv, h⟩
    rw [show q' n = h1.choose from dif_pos h1]
    exact hi' n h1.choose_spec.1 hv (h1.choose_spec.2.symm.trans h)
  refine ⟨q', fun W hW => mem_map.2 ?_, ?_⟩
  · filter_upwards [key W hW] with n ⟨v, hv, h⟩
    change q' n ∈ W
    rw [hq' hv.2 h]; exact hv.1
  · filter_upwards [key univ univ_mem] with n ⟨v, hv, h⟩
    rw [hq' hv.2 h]; exact h

end SFT
