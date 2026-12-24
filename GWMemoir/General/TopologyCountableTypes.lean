import GWMemoir.General.TopologyConvergingDiscs
import GWMemoir.General.TopologyCountable
import GWMemoir.General.DomainFamilyFixedType
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Countably many deformations contain all stable noded surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2 (the second countability of the
space of stable noded surfaces), Theorem 2.13, §3.4, Lemmas 3.32–3.34.

Only the existence of the uniformizing families (Theorem 2.13) is used.  A closed noded surface `(S, j, M, D)` is described by
finitely many holomorphic discs `h_l` which cover `S`, an embedding `f : S → V` which sends the special points to given
vectors, and finite combinatorial data (`SurfacePresentation`).  For given combinatorial data the derivatives of the maps
`f ∘ h_l` are points of a second countable space (`SurfacePresentation.jets`).  If the maps of `(S', j', M', D')` are
near those of `(S, j, M, D)`, then `(S', j', M', D') ≅ (S, k, M, D)` with `k` near `j`
(`ConvergingDiscs.exists_diffeo`), and `(S, k, M, D) ≅ (S, j(v), M, D)` for a small parameter `v` of the
deformation, which is effective (`exists_isomorphisms_fixedType`).  Hence countably many deformations suffice.

* `eventually_iso_deformation`: `(S, k, M, D) ≅ (S, j(v), M, D)` for `k` near `j`.
* `SurfacePresentation`, `exists_surfacePresentation`.
* `SurfacePresentation.eventually_iso`: the surfaces with a presentation near a given one.
* **`countableStrata`**: `CountableStrata L` for finite `L`, from Theorem 2.13.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

variable {L : Type}

/-- The surface of a noded surface is not empty. -/
lemma nonempty_surface {m : ℕ} (X : NodalSurface m) : Nonempty X.S := by
  have := X.connected
  obtain ⟨q⟩ := (inferInstance : Nonempty (Quot fun x y : X.S => s(x, y) ∈ X.nodes))
  exact ⟨q.out⟩

/-! ## 1. The structures near `j` -/

/-- **The structures `k` near `j` belong to the deformation**: `(S, k, M, D) ≅ (S, j(v), M, D)`, and `(0, v) ∈ O`. -/
theorem eventually_iso_deformation {α : MarkedSurface L} (ha : α.Admissible) (hst : α.IsStable) (F : LocalFamily α) :
    ∀ᶠ k in 𝓝 α.X.j, ∃ o : F.O, o.1.1 = 0 ∧
      Nonempty (MarkedSurface.Iso (α.withJ k) (α.withJ (F.𝔡.j o.1.2))) := by
  have := nonempty_surface α.X
  have hJ : ∀ᶠ v in 𝓝 (0 : F.𝔡.E), SmoothJ F.𝔡.j v :=
    Filter.Eventually.mono (F.𝔡.isOpen_V.mem_nhds F.𝔡.zero_mem) fun v hv => F.𝔡.smooth v hv
  have hker : ∀ V ∈ Gamma0 α.Z, IsDbar (F.𝔡.j 0) V (0 : Omega01 (F.𝔡.j 0)).val → V = 0 := by
    rw [F.𝔡.j_zero]
    exact fun V hV hd => MarkedSurface.dbar_injective_of_stable hst hV hd
  obtain ⟨U, hU, hU0, ν, G, hν0, -, hG⟩ := exists_isomorphisms_fixedType (MarkedSurface.finite_Z ha) hJ
    (represents_ksHalf hker hJ.self_of_nhds (F.𝔡.effective 0 F.𝔡.zero_mem))
  rw [F.𝔡.j_zero] at hU0 hν0
  have hνc : ContinuousAt ν α.X.j := (hG _ hU0).2.2.2.1
  have hO : ∀ᶠ k in 𝓝 α.X.j, ((0, ν k) : F.toGluingData.Param) ∈ F.O := by
    have h1 : ContinuousAt (fun k => ((0, ν k) : F.toGluingData.Param)) α.X.j := continuousAt_const.prodMk hνc
    exact h1.preimage_mem_nhds (F.isOpen_O.mem_nhds (by rw [hν0]; exact F.zero_mem))
  filter_upwards [hU.mem_nhds hU0, hO] with k hk hko
  obtain ⟨⟨H, hH, h1, h2⟩, hfix, -⟩ := hG k hk
  have hfix' : ∀ x ∈ α.Z, H x = x := fun x hx => (hH x).trans (hfix x hx)
  refine ⟨⟨_, hko⟩, rfl, ⟨⟨isoOfHol H h1 h2 (fun i => i.elim0) ?_, fun l => ?_⟩⟩⟩
  · change Sym2.map H '' α.X.nodes = α.X.nodes
    refine (image_congr fun p hp => ?_).trans (image_id _)
    induction p with
    | h x y =>
      rw [Sym2.map_mk, id, hfix' x (Or.inr ⟨_, hp, Sym2.mem_mk_left x y⟩),
        hfix' y (Or.inr ⟨_, hp, Sym2.mem_mk_right x y⟩)]
  · change H '' α.P l = α.P l
    exact (image_congr fun x hx => hfix' x (Or.inl (mem_iUnion.2 ⟨l, hx⟩))).trans (image_id _)

/-! ## 2. Presentations -/

/-- The vector space `V` of the embeddings. -/
abbrev PresentationSpace (n r : ℕ) : Type := EuclideanSpace ℝ (Fin n) × (Fin r → ℝ)

/-- **A presentation of a noded surface**: `N` holomorphic discs `h_l = φ_l⁻¹` of radius `1` whose parts of radius `1/4` cover `S`, an
embedding `f : S → V`, the special points `z_a` with `f(z_a) = (0, e_a)`, the labels `P₀` and the pairs `D₀` of indices. -/
structure SurfacePresentation (β : MarkedSurface L) (N r n : ℕ) (c : ℝ) (P₀ : L → Set (Fin r))
    (D₀ : Set (Sym2 (Fin r))) where
  φ : Fin N → OpenPartialHomeomorph β.X.S ℂ
  f : β.X.S → PresentationSpace n r
  z : Fin r → β.X.S
  hol : ∀ l, HolChart β.X.j (φ l)
  target : ∀ l, closedBall 0 1 ⊆ (φ l).target
  cover : ∀ x, ∃ l, ∃ w ∈ ball (0 : ℂ) (1 / 4), (φ l).symm w = x
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, PresentationSpace n r) ∞ f
  injective : Injective f
  immersion : ∀ x, Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, PresentationSpace n r) f x)
  pos : 0 < c
  sep : ∀ l, ∀ w ∈ ball (0 : ℂ) (1 / 4), ∀ y, ‖f ((φ l).symm w) - f y‖ < c →
    ∃ w' ∈ closedBall (0 : ℂ) (3 / 8), (φ l).symm w' = y
  f_z : ∀ a, f (z a) = (0, Pi.single a 1)
  P_eq : ∀ l, β.P l = z '' P₀ l
  D_eq : β.X.nodes = Sym2.map z '' D₀

/-- An embedding which sends given points to the vectors `(0, e_a)`. -/
private lemma exists_embedding_points {X : NodalSurface 0} {r : ℕ} {z : Fin r → X.S} (hz : Injective z) :
    ∃ (n : ℕ) (f : X.S → PresentationSpace n r), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, PresentationSpace n r) ∞ f ∧ Injective f ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, PresentationSpace n r) f x)) ∧ ∀ a, f (z a) = (0, Pi.single a 1) := by
  classical
  obtain ⟨n, f₀, h1, h2, h3⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E2)) (M := X.S)
  have hρ : ∀ a : Fin r, ∃ ρ : X.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ ∧ ρ (z a) = 1 ∧ ∀ b, b ≠ a → ρ (z b) = 0 := by
    intro a
    obtain ⟨ρ, k1, k2, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, E2) (s := z '' {a}ᶜ) (t := {z a})
      ((toFinite ({a}ᶜ : Set (Fin r))).image z).isClosed isClosed_singleton
      (disjoint_singleton_right.2 fun ⟨b, hb, hba⟩ => hb (hz hba))
    exact ⟨ρ, ρ.contMDiff, k2 rfl, fun b hb => k1 (mem_image_of_mem z hb)⟩
  choose ρ k1 k2 k3 using hρ
  let g : PresentationSpace n r → PresentationSpace n r := fun p => (p.1 - ∑ a, p.2 a • f₀ (z a), p.2)
  let T : PresentationSpace n r → EuclideanSpace ℝ (Fin n) := fun p => p.1 + ∑ a, p.2 a • f₀ (z a)
  have hsum : ContDiff ℝ ∞ fun p : PresentationSpace n r => ∑ a, p.2 a • f₀ (z a) :=
    ContDiff.sum fun a _ => ((contDiff_apply ℝ ℝ a).comp contDiff_snd).smul contDiff_const
  have hg : ContDiff ℝ ∞ g := (contDiff_fst.sub hsum).prodMk contDiff_snd
  have hT : ContDiff ℝ ∞ T := contDiff_fst.add hsum
  let f : X.S → PresentationSpace n r := fun x => g (f₀ x, fun a => ρ a x)
  have hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, PresentationSpace n r) ∞ f :=
    hg.contMDiff.comp (h1.prodMk_space (contMDiff_pi_space.2 k1))
  have hTf : ∀ x, T (f x) = f₀ x := fun x => by simp [T, f, g]
  refine ⟨n, f, hf, fun x y hxy => h2.injective (by rw [← hTf x, ← hTf y, hxy]), fun x => ?_, fun a => ?_⟩
  · have a1 : HasMFDerivAt 𝓘(ℝ, PresentationSpace n r) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) T (f x) (fderiv ℝ T (f x)) :=
      (hT.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt
    have a2 := a1.comp x (hf.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    have a3 : T ∘ f = f₀ := funext hTf
    rw [a3] at a2
    have a4 := h3 x
    rw [a2.mfderiv] at a4
    exact Injective.of_comp (f := fderiv ℝ T (f x)) a4
  · have b1 : (fun b => ρ b (z a)) = Pi.single a 1 := funext fun b => by
      by_cases h : b = a
      · subst h; rw [k2, Pi.single_eq_same]
      · rw [k3 b a (Ne.symm h), Pi.single_eq_of_ne h]
    change g (f₀ (z a), fun b => ρ b (z a)) = _
    rw [b1]
    refine Prod.ext ?_ rfl
    change f₀ (z a) - ∑ b, (Pi.single a (1 : ℝ) : Fin r → ℝ) b • f₀ (z b) = 0
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, sub_self]

/-- **Every noded surface has a presentation.** -/
theorem exists_surfacePresentation {β : MarkedSurface L} (ha : β.Admissible) :
    ∃ (N r n m : ℕ) (P₀ : L → Set (Fin r)) (D₀ : Set (Sym2 (Fin r))),
      Nonempty (SurfacePresentation β N r n (1 / ((m : ℝ) + 1)) P₀ D₀) := by
  classical
  -- the special points
  have := (MarkedSurface.finite_Z ha).to_subtype
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin β.Z
  let z : Fin r → β.X.S := fun a => (e.symm a).1
  have hz : Injective z := fun a b h => e.symm.injective (Subtype.ext h)
  have hzr : ∀ x ∈ β.Z, ∃ a, z a = x := fun x hx => ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  obtain ⟨n, f, hf, hfi, hfd, hfz⟩ := exists_embedding_points hz
  -- the discs
  choose φ₀ h1 h2 h3 h4 h5 using fun p : β.X.S => exists_unit_chart (k := β.X.j) p univ_mem
  have hopen : ∀ (p : β.X.S) (R : ℝ), R ≤ 1 → IsOpen ((φ₀ p).symm '' ball 0 R) := fun p R hR =>
    (φ₀ p).isOpen_image_symm_of_subset_target isOpen_ball
      ((ball_subset_ball hR).trans (ball_subset_closedBall.trans (h4 p)))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p => (φ₀ p).symm '' ball 0 (1 / 4))
    (fun p => hopen p _ (by norm_num)) fun p _ => mem_iUnion.2 ⟨p, 0, mem_ball_self (by norm_num), by
      rw [← h3 p, (φ₀ p).left_inv (h2 p)]⟩
  let φ : Fin t.card → OpenPartialHomeomorph β.X.S ℂ := fun l => φ₀ (t.equivFin.symm l).1
  -- the separation
  have hsep : ∀ l : Fin t.card, ∃ c > (0 : ℝ), ∀ w ∈ ball (0 : ℂ) (1 / 4), ∀ y, ‖f ((φ l).symm w) - f y‖ < c →
      ∃ w' ∈ closedBall (0 : ℂ) (3 / 8), (φ l).symm w' = y := fun l => by
    set p := (t.equivFin.symm l).1
    have hK : IsCompact ((φ₀ p).symm '' closedBall 0 (1 / 4)) := (isCompact_closedBall _ _).image_of_continuousOn
      ((φ₀ p).continuousOn_symm.mono ((closedBall_subset_closedBall (by norm_num)).trans (h4 p)))
    have hK' : IsCompact ((φ₀ p).symm '' ball 0 (3 / 8))ᶜ := (hopen p _ (by norm_num)).isClosed_compl.isCompact
    have hd : Disjoint (f '' ((φ₀ p).symm '' closedBall 0 (1 / 4))) (f '' ((φ₀ p).symm '' ball 0 (3 / 8))ᶜ) := by
      refine (disjoint_image_iff hfi).2 (disjoint_compl_right_iff_subset.2 (image_mono ?_))
      exact closedBall_subset_ball (by norm_num)
    obtain ⟨c, hc, hcd⟩ := Metric.exists_pos_forall_lt_edist (hK.image hf.continuous)
      (hK'.image hf.continuous).isClosed hd
    refine ⟨c, hc, fun w hw y hy => ?_⟩
    by_contra hne
    have a1 : y ∈ ((φ₀ p).symm '' ball 0 (3 / 8))ᶜ := fun ⟨w', hw', e'⟩ => hne ⟨w', ball_subset_closedBall hw', e'⟩
    have a2 := hcd _ (mem_image_of_mem f (mem_image_of_mem _ (ball_subset_closedBall hw))) _ (mem_image_of_mem f a1)
    rw [edist_dist, dist_eq_norm] at a2
    have a3 : (c : ℝ) < ‖f ((φ₀ p).symm w) - f y‖ := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at a2
      exact a2.1
    exact absurd hy (not_lt.2 a3.le)
  choose c hc hcs using hsep
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ l, 1 / ((m : ℝ) + 1) < c l := by
    have h6 : ∀ᶠ m : ℕ in atTop, ∀ l, 1 / ((m : ℝ) + 1) < c l :=
      Filter.eventually_all.2 fun l => tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (hc l))
    exact h6.exists
  refine ⟨t.card, r, n, m, fun l => z ⁻¹' β.P l, Sym2.map z ⁻¹' β.X.nodes, ⟨{
    φ := φ, f := f, z := z, hol := fun l => h1 _, target := fun l => h4 _
    cover := fun x => ?_, smooth := hf, injective := hfi, immersion := hfd, pos := by positivity
    sep := fun l w hw y hy => hcs l w hw y (hy.trans (hm l)), f_z := hfz, P_eq := fun l => ?_, D_eq := ?_ }⟩⟩
  · obtain ⟨p, hp, w, hw, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    refine ⟨t.equivFin ⟨p, hp⟩, w, hw, ?_⟩
    change (φ₀ (t.equivFin.symm (t.equivFin ⟨p, hp⟩)).1).symm w = x
    rw [Equiv.symm_apply_apply]; exact hx
  · refine (image_preimage_eq_of_subset fun x hx => ?_).symm
    exact hzr x (Or.inl (mem_iUnion.2 ⟨l, hx⟩))
  · refine (image_preimage_eq_of_subset fun p hp => ?_).symm
    induction p with
    | h x y =>
      obtain ⟨a, rfl⟩ := hzr x (Or.inr ⟨_, hp, Sym2.mem_mk_left x y⟩)
      obtain ⟨b, rfl⟩ := hzr y (Or.inr ⟨_, hp, Sym2.mem_mk_right _ y⟩)
      exact ⟨s(a, b), rfl⟩

/-! ## 3. The space of the jets -/

/-- The multilinear maps of a finite-dimensional space form a second countable space. -/
private lemma secondCountable_multilinear (i n r : ℕ) :
    SecondCountableTopology (ℂ [×i]→L[ℝ] PresentationSpace n r) := by
  have : Module.Finite ℝ (MultilinearMap ℝ (fun _ : Fin i => ℂ) (PresentationSpace n r)) :=
    Module.Finite.multilinearMap
  have : FiniteDimensional ℝ (ℂ [×i]→L[ℝ] PresentationSpace n r) :=
    Module.Finite.of_injective (N := MultilinearMap ℝ (fun _ : Fin i => ℂ) (PresentationSpace n r))
      ({ toFun := fun f => f.toMultilinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        (ℂ [×i]→L[ℝ] PresentationSpace n r) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin i => ℂ) (PresentationSpace n r))
      ContinuousMultilinearMap.toMultilinearMap_injective
  have : ProperSpace (ℂ [×i]→L[ℝ] PresentationSpace n r) := FiniteDimensional.proper ℝ _
  infer_instance

/-- **The space of the derivatives** of `N` maps from the closed disc to `V`. -/
abbrev JetSpace (N r n : ℕ) : Type :=
  Fin N → ∀ i : ℕ, C(closedBall (0 : ℂ) 1, ℂ [×i]→L[ℝ] PresentationSpace n r)

private lemma secondCountable_jetSpace (N r n : ℕ) : SecondCountableTopology (JetSpace N r n) := by
  have := fun i => secondCountable_multilinear i n r
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  infer_instance

namespace SurfacePresentation

variable {β : MarkedSurface L} {N r n : ℕ} {c : ℝ} {P₀ : L → Set (Fin r)} {D₀ : Set (Sym2 (Fin r))}

lemma contDiffAt (p : SurfacePresentation β N r n c P₀ D₀) (l : Fin N) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    ContDiffAt ℝ ∞ (fun w => p.f ((p.φ l).symm w)) w := by
  rw [← contMDiffAt_iff_contDiffAt]
  exact ContMDiffAt.comp w (g := p.f) p.smooth.contMDiffAt ((p.hol l).smooth_symm w (p.target l hw))

/-- **The derivatives of the maps `f ∘ h_l`** on the closed discs. -/
def jets (p : SurfacePresentation β N r n c P₀ D₀) : JetSpace N r n := fun l i =>
  ⟨fun w => iteratedFDeriv ℝ i (fun w => p.f ((p.φ l).symm w)) w.1, continuous_iff_continuousAt.2 fun w =>
    ContinuousAt.comp (g := iteratedFDeriv ℝ i fun w => p.f ((p.φ l).symm w))
      ((p.contDiffAt l w.2).iteratedFDeriv_right (m := 0) (i := i) (by exact_mod_cast le_top)).continuousAt
      continuous_subtype_val.continuousAt⟩

/-- **The surfaces with a presentation near that of `β`** are isomorphic to members of the deformation of `β`. -/
theorem eventually_iso (p : SurfacePresentation β N r n c P₀ D₀) (ha : β.Admissible) (hst : β.IsStable)
    (F : LocalFamily β) : ∃ O ∈ 𝓝 p.jets, ∀ (β' : MarkedSurface L) (p' : SurfacePresentation β' N r n c P₀ D₀),
      p'.jets ∈ O → ∃ o : F.O, o.1.1 = 0 ∧ Nonempty (MarkedSurface.Iso β' (β.withJ (F.𝔡.j o.1.2))) := by
  have := nonempty_surface β.X
  let I : Type 1 := Σ β' : MarkedSurface L, SurfacePresentation β' N r n c P₀ D₀
  let 𝓁 : Filter I := comap (fun i => i.2.jets) (𝓝 p.jets)
  have hconv : ∀ l (i : ℕ), TendstoUniformlyOn
      (fun (q : I) => iteratedFDeriv ℝ i (fun w => q.2.f ((q.2.φ l).symm w)))
      (iteratedFDeriv ℝ i fun w => p.f ((p.φ l).symm w)) 𝓁 (closedBall 0 1) := fun l i => by
    have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
    have h1 : Tendsto (fun q : I => q.2.jets l i) 𝓁 (𝓝 (p.jets l i)) :=
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 tendsto_comap l) i)
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact ContinuousMap.tendsto_iff_tendstoUniformly.1 h1
  have H : ConvergingDiscs 𝓁 β.X p.φ p.f (fun q => q.1.X) (fun q => q.2.φ) (fun q => q.2.f) c :=
    { hol := p.hol, target := p.target, cover := p.cover, smooth := p.smooth, injective := p.injective
      immersion := p.immersion, hol' := fun q => q.2.hol, target' := fun q => q.2.target, cover' := fun q => q.2.cover
      smooth' := fun q => q.2.smooth, pos := p.pos, sep := fun q => q.2.sep
      conv := fun l w hw => by
        have hw' : ∀ᶠ y in 𝓝 w, y ∈ closedBall (0 : ℂ) 1 :=
          mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall
        refine ⟨?_, hw'.mono fun y hy => p.contDiffAt l hy, fun i _ => ?_⟩
        · filter_upwards [tendsto_snd.eventually hw'] with q hq using q.1.2.contDiffAt l hq
        · have h1 : ContinuousAt (iteratedFDeriv ℝ i fun w => p.f ((p.φ l).symm w)) w :=
            ((p.contDiffAt l (ball_subset_closedBall hw)).iteratedFDeriv_right (m := 0) (i := i)
              (by exact_mod_cast le_top)).continuousAt
          rw [Metric.tendsto_nhds]
          intro ε hε
          have h2 := Metric.tendstoUniformlyOn_iff.1 (hconv l i) (ε / 2) (by positivity)
          have h3 := Metric.tendsto_nhds.1 h1.tendsto (ε / 2) (by positivity)
          filter_upwards [tendsto_fst.eventually h2, tendsto_snd.eventually h3, tendsto_snd.eventually hw']
            with q a b d
          calc _ ≤ _ + dist (iteratedFDeriv ℝ i (fun w => p.f ((p.φ l).symm w)) q.2) _ := dist_triangle _ _ _
            _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact a _ d) b
            _ = ε := by ring }
  obtain ⟨k, hk, hΦ⟩ := H.exists_diffeo
  obtain ⟨O, hO, hOs⟩ := mem_comap.1 ((hk.eventually (eventually_iso_deformation ha hst F)).and hΦ)
  refine ⟨O, hO, fun β' p' hp' => ?_⟩
  obtain ⟨⟨o, ho, ⟨g⟩⟩, Φ, hΦh, hΦx⟩ := hOs (show (⟨β', p'⟩ : I) ∈ _ from hp')
  have hz : ∀ a, Φ (p'.z a) = p.z a := fun a => hΦx _ _ ((p'.f_z a).trans (p.f_z a).symm)
  have hz' : (fun a => Φ (p'.z a)) = p.z := funext hz
  let g' : MarkedSurface.Iso β' (β.withJ (k ⟨β', p'⟩)) :=
    ⟨{ φ := Φ
       holo := hΦh
       marked := fun i => i.elim0
       nodes := by
        change Sym2.map Φ '' β'.X.nodes = β.X.nodes
        rw [p'.D_eq, p.D_eq, image_image]
        refine image_congr fun q _ => ?_
        rw [Sym2.map_map]; exact congrArg (fun h => Sym2.map h q) hz' },
      fun l => by
        change Φ '' β'.P l = β.P l
        rw [p'.P_eq, p.P_eq, image_image]
        exact image_congr fun a _ => hz a⟩
  exact ⟨o, ho, ⟨g'.trans g⟩⟩

end SurfacePresentation

/-! ## 4. Countably many deformations -/

/-- **Countably many deformations contain every stable noded surface**, from the local families of Theorem 2.13. -/
theorem countableStrata [Finite L] (h213 : Theorem_2_13 L .exponential) : CountableStrata L := by
  -- a family about every surface
  have h1 : ∀ β : MarkedSurface L, β.Admissible → β.IsStable → ∃ F : LocalFamily β,
      IsUniformizing .exponential F ∧ F.𝔡.IsStronglyComplex := fun β ha hs => by
    obtain ⟨𝔡, hd⟩ := prop_2_7 L β ha hs
    obtain ⟨G, hG, -⟩ := exists_gluingData ha hs 𝔡 isOpen_univ (subset_univ _)
    obtain ⟨F, hF, hun⟩ := h213 β ha hs G
    exact ⟨F, hun, by rw [hF, hG]; exact hd⟩
  choose F hF1 hF2 using h1
  let K : Type := Σ (N : ℕ) (r : ℕ) (_ : ℕ) (_ : ℕ), (L → Set (Fin r)) × Set (Sym2 (Fin r))
  have hfin : ∀ r : ℕ, Countable ((L → Set (Fin r)) × Set (Sym2 (Fin r))) := fun r => by
    have h1 : Finite (Set (Fin r)) := inferInstance
    have h2 : Finite (Set (Sym2 (Fin r))) := inferInstance
    have h3 : Finite (L → Set (Fin r)) := Pi.finite
    exact Finite.to_countable
  have : Countable K := by dsimp only [K]; infer_instance
  -- the presentations with given combinatorial data
  have key : ∀ κ : K, ∃ 𝒮 : Set (Σ α : MarkedSurface L, LocalFamily α), 𝒮.Countable ∧
      (∀ s ∈ 𝒮, s.1.Admissible ∧ s.1.IsStable ∧ IsUniformizing .exponential s.2 ∧ s.2.𝔡.IsStronglyComplex) ∧
      ∀ β : MarkedSurface L, β.Admissible → β.IsStable →
        Nonempty (SurfacePresentation β κ.1 κ.2.1 κ.2.2.1 (1 / ((κ.2.2.2.1 : ℝ) + 1)) κ.2.2.2.2.1 κ.2.2.2.2.2) →
        ∃ s ∈ 𝒮, ∃ o : s.2.O, o.1.1 = 0 ∧ Nonempty (MarkedSurface.Iso β (s.1.withJ (s.2.𝔡.j o.1.2))) := by
    rintro ⟨N, r, n, m, P₀, D₀⟩
    have := secondCountable_jetSpace N r n
    let R : Set (JetSpace N r n) := {x | ∃ (β : MarkedSurface L) (_ : β.Admissible) (_ : β.IsStable)
      (p : SurfacePresentation β N r n (1 / ((m : ℝ) + 1)) P₀ D₀), p.jets = x}
    have h2 : ∀ x : R, ∃ (s : Σ α : MarkedSurface L, LocalFamily α), (s.1.Admissible ∧ s.1.IsStable ∧
        IsUniformizing .exponential s.2 ∧ s.2.𝔡.IsStronglyComplex) ∧ ∃ O ∈ 𝓝 x.1,
          ∀ (β' : MarkedSurface L) (p' : SurfacePresentation β' N r n (1 / ((m : ℝ) + 1)) P₀ D₀), p'.jets ∈ O →
            ∃ o : s.2.O, o.1.1 = 0 ∧ Nonempty (MarkedSurface.Iso β' (s.1.withJ (s.2.𝔡.j o.1.2))) := by
      rintro ⟨_, β, ha, hs, p, rfl⟩
      exact ⟨⟨β, F β ha hs⟩, ⟨ha, hs, hF1 β ha hs, hF2 β ha hs⟩, p.eventually_iso ha hs (F β ha hs)⟩
    choose s hs O hO hiso using h2
    obtain ⟨t, htc, ht⟩ := TopologicalSpace.countable_cover_nhds (α := R) (f := fun x => Subtype.val ⁻¹' O x)
      fun x => continuous_subtype_val.continuousAt.preimage_mem_nhds (hO x)
    refine ⟨s '' t, htc.image s, ?_, fun β ha hst ⟨p⟩ => ?_⟩
    · rintro _ ⟨x, -, rfl⟩; exact hs x
    · have h3 : (⟨p.jets, β, ha, hst, p, rfl⟩ : R) ∈ ⋃ x ∈ t, Subtype.val ⁻¹' O x := by rw [ht]; trivial
      obtain ⟨x, hx, h4⟩ := mem_iUnion₂.1 h3
      exact ⟨s x, mem_image_of_mem s hx, hiso x β p h4⟩
  choose 𝒮 h2 h3 h4 using key
  refine ⟨⋃ κ, 𝒮 κ, countable_iUnion h2, fun s hs => ?_, fun β ha hs => ?_⟩
  · obtain ⟨κ, hκ⟩ := mem_iUnion.1 hs
    exact h3 κ s hκ
  · obtain ⟨N, r, n, m, P₀, D₀, hp⟩ := exists_surfacePresentation ha
    obtain ⟨s, hs', h5⟩ := h4 ⟨N, r, n, m, P₀, D₀⟩ β ha hs hp
    exact ⟨s, mem_iUnion.2 ⟨_, hs'⟩, h5⟩

end GWMemoir.General
