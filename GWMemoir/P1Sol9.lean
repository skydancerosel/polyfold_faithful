import GWMemoir.P1Sol8

/-!
# The normal forms are exactly the solutions with standard ghosts

The converse of `p1so_nf` (HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
Definitions 1.2–1.5).

* `p1soG`, `p1soG_par`, `p1soCE`: a surface which is the disjoint union `NTSph k` of standard
  spheres through a holomorphic diffeomorphism `ψ`: its components are parametrized by `S²` and
  indexed by `Fin (k + 1)`.
* `p1soG_genus`: with `k` nodes the arithmetic genus is zero.
* `p1soG_hol`, `p1soG_class`: a map which is an automorphism of `S²` on the component `0` and
  constant on the others is holomorphic and has the class `[ℙ¹]`.
* `P1soSol α`: `α` is a solution of `∂̄ u = 0` of arithmetic genus zero and of the class `[ℙ¹]`.
* `p1so_sol_of_nf`: the maps in normal form are solutions with standard ghosts; in particular the
  hypotheses of `p1so_nf` hold on each of the four shapes.
* **`p1so_nf_iff`**: the solutions with standard ghosts are exactly the maps in normal form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

/-! ## 1. Surfaces which are disjoint unions of standard spheres -/

section Sph

variable {m k : ℕ} {X : NodalSurface m}
  (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S (NTSph k) ∞)

/-- The parametrization of the component `v`. -/
def p1soG (v : Fin (k + 1)) (z : S2) : X.S := ψ.symm (NTSph.comp k v z)

/-- The differential of `ψ`, in the coordinates `E2`. -/
def p1soDp (y : X.S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y

lemma p1soG_psi (v : Fin (k + 1)) (z : S2) : ψ (p1soG ψ v z) = NTSph.comp k v z :=
  ψ.apply_symm_apply _

lemma p1soG_smooth (v : Fin (k + 1)) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1soG ψ v) :=
  ψ.symm.contMDiff.comp (NTSph.contMDiff_comp k v)

lemma p1soG_exists (y : X.S) : ∃ v z, p1soG ψ v z = y := by
  obtain ⟨v, z, h⟩ := NTSph.exists_comp (ψ y)
  exact ⟨v, z, by rw [p1soG, h, ψ.symm_apply_apply]⟩

lemma p1soG_chain (v : Fin (k + 1)) (z : S2) (w : E2) :
    p1soDp ψ (p1soG ψ v z) (p1soDg X (p1soG ψ v) z w) = w := by
  have h1 := mfderiv_comp z ((ψ.contMDiff (p1soG ψ v z)).mdifferentiableAt (by simp))
    ((p1soG_smooth ψ v z).mdifferentiableAt (by simp))
  have h2 : ψ ∘ p1soG ψ v = NTSph.comp k v := funext (p1soG_psi ψ v)
  have h3 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NTSph.comp k v) z : E2 →L[ℝ] E2) =
      ContinuousLinearMap.id ℝ E2 := by
    have e := NTSph.mfderiv_comp_eq (I' := 𝓘(ℝ, E2)) k v (id : NTSph k → NTSph k) z
    rw [mfderiv_id] at e
    exact e.symm
  rw [h2] at h1
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T w) (h3.symm.trans h1)).symm

lemma p1soG_chain' (v : Fin (k + 1)) (z : S2) (w : E2) :
    p1soDg X (p1soG ψ v) z (p1soDp ψ (p1soG ψ v z) w) = w := by
  have h : (p1soDp ψ (p1soG ψ v z)).toLinearMap ∘ₗ (p1soDg X (p1soG ψ v) z).toLinearMap = 1 :=
    LinearMap.ext (p1soG_chain ψ v z)
  exact congrArg (fun T : E2 →ₗ[ℝ] E2 => T w) (mul_eq_one_comm.1 h)

/-- The hypothesis that `ψ` is holomorphic. -/
def P1soPsiHol : Prop := ∀ y, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y : E2 →L[ℝ] E2).comp (X.j.J y) =
  ((NTSph.ntJ k).J (ψ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y)

variable {ψ}

/-- **The components of a disjoint union of standard spheres are parametrized by `S²`.** -/
theorem p1soG_par (hψ : P1soPsiHol ψ) (v : Fin (k + 1)) :
    P1soPar X (p1soG ψ v (pt 0)) (p1soG ψ v) := by
  have hc := (p1soG_smooth ψ v).continuous
  have hclop : IsClopen (range (p1soG ψ v)) := by
    refine ⟨(isCompact_range hc).isClosed, ?_⟩
    have h := ψ.symm.toHomeomorph.isOpenMap _ (NTSph.isOpenEmbedding_comp k v).isOpen_range
    rwa [← range_comp] at h
  refine ⟨p1soG_smooth ψ v, ψ.symm.injective.comp (NTSph.isOpenEmbedding_comp k v).injective,
    Subset.antisymm ?_ (hclop.connectedComponent_subset (mem_range_self _)), fun z a b h => ?_,
    fun z w => ?_⟩
  · exact (isPreconnected_range hc).subset_connectedComponent (mem_range_self _)
  · rw [← p1soG_chain ψ v z a, h, p1soG_chain]
  · have h1 : ∀ w, p1soDp ψ (p1soG ψ v z) (X.j.J (p1soG ψ v z) w) =
        jStdMap z (p1soDp ψ (p1soG ψ v z) w) := fun w => by
      have h2 := congrArg (fun T : E2 →L[ℝ] E2 => T w) (hψ (p1soG ψ v z))
      have h3 : (NTSph.ntJ k).J (ψ (p1soG ψ v z)) = jStdMap z := by
        rw [p1soG_psi]; exact NTSph.ntJ_comp k v z
      rw [h3] at h2
      exact h2
    rw [← p1soG_chain' ψ v z (X.j.J _ _), h1, p1soG_chain]

lemma p1soG_comp_inj (hψ : P1soPsiHol ψ) {v w : Fin (k + 1)}
    (h : p1soK X (p1soG ψ v (pt 0)) = p1soK X (p1soG ψ w (pt 0))) : v = w := by
  have h1 := p1soK_eq.1 h
  rw [← (p1soG_par hψ w).range_eq] at h1
  obtain ⟨z, hz⟩ := h1
  exact (NTSph.comp_inj.1 (ψ.symm.injective hz)).1.symm

lemma p1soG_comp_mk (hψ : P1soPsiHol ψ) (v : Fin (k + 1)) (z : S2) :
    p1soK X (p1soG ψ v z) = p1soK X (p1soG ψ v (pt 0)) :=
  p1soK_eq.2 ((p1soG_par hψ v).mem z)

/-- The components are indexed by `Fin (k + 1)`. -/
def p1soCE (hψ : P1soPsiHol ψ) : Fin (k + 1) ≃ ConnectedComponents X.S :=
  Equiv.ofBijective (fun v => p1soK X (p1soG ψ v (pt 0)))
    ⟨fun _ _ h => p1soG_comp_inj hψ h, fun C => by
      obtain ⟨v, z, h⟩ := p1soG_exists ψ C.out
      refine ⟨v, ?_⟩
      change p1soK X (p1soG ψ v (pt 0)) = C
      rw [← p1soG_comp_mk hψ v z, h, p1soK_out]⟩

/-- A simply connected space has genus zero. -/
lemma p1so_genus_sc {C : Type} [TopologicalSpace C] [SimplyConnectedSpace C] (y : C) :
    NodalSurface.genusOf C y = 0 := by
  have h1 : Subsingleton (FundamentalGroup C y) := inferInstance
  have h2 : Subsingleton (Additive (Abelianization (FundamentalGroup C y))) :=
    (Quotient.mk_surjective (s := QuotientGroup.leftRel _)).subsingleton
  rw [NodalSurface.genusOf, Module.finrank_zero_of_subsingleton]

/-- **The arithmetic genus** of a disjoint union of `k + 1` spheres with `k` nodes is zero. -/
theorem p1soG_genus (hψ : P1soPsiHol ψ) (hn : X.nodes.ncard = k) : X.arithGenus = 0 := by
  classical
  let _ := Fintype.ofEquiv _ (p1soCE hψ)
  have h1 : ∀ C : ConnectedComponents X.S, ((NodalSurface.genusOf (connectedComponent C.out)
      ⟨C.out, mem_connectedComponent⟩ : ℤ) - 1) = -1 := fun C => by
    obtain ⟨v, hv⟩ := (p1soCE hψ).surjective C
    have h2 : connectedComponent C.out = connectedComponent (p1soG ψ v (pt 0)) :=
      p1soK_eq'.1 (by rw [p1soK_out]; exact hv.symm)
    have h3 := (p1soG_par hψ v).simplyConnected
    rw [← h2] at h3
    rw [p1so_genus_sc]; rfl
  rw [NodalSurface.arithGenus, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun C _ => h1 C,
    Finset.sum_const, Finset.card_univ, ← Fintype.card_congr (p1soCE hψ), Fintype.card_fin, hn]
  simp only [nsmul_eq_mul]; push_cast; ring

/-! ## 2. The map -/

variable {u : X.S → S2} {A : HolAutS2} {c : S2}

/-- **The map is smooth and holomorphic.** -/
theorem p1soG_hol (hψ : P1soPsiHol ψ) (h0 : ∀ z, u (p1soG ψ 0 z) = A.φ z)
    (h1 : ∀ v, v ≠ 0 → ∀ z, u (p1soG ψ v z) = c) : P1soHol X u := by
  have hs : ∀ v, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (u ∘ p1soG ψ v) := fun v => by
    by_cases hv : v = 0
    · subst hv
      have : u ∘ p1soG ψ 0 = A.φ := funext h0
      rw [this]; exact A.smooth_φ
    · have : u ∘ p1soG ψ v = fun _ => c := funext (h1 v hv)
      rw [this]; exact contMDiff_const
  have hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u := by
    have h2 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (u ∘ ψ.symm) := fun y => by
      obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
      exact (NTSph.contMDiffAt_comp_iff k v _ z).2 (hs v z)
    have h3 : (u ∘ ψ.symm) ∘ ψ = u := funext fun y => congrArg u (ψ.symm_apply_apply y)
    rw [← h3]; exact h2.comp ψ.contMDiff
  refine ⟨fun y => hu y, fun y w => ?_⟩
  obtain ⟨v, z, rfl⟩ := p1soG_exists ψ y
  have hch : ∀ w, p1soDu X u (p1soG ψ v z) (p1soDg X (p1soG ψ v) z w) =
      p1soDs (u ∘ p1soG ψ v) z w := fun w => by
    have h2 := mfderiv_comp z ((hu (p1soG ψ v z)).mdifferentiableAt (by simp))
      ((p1soG_smooth ψ v z).mdifferentiableAt (by simp))
    exact (congrArg (fun T : E2 →L[ℝ] E2 => T w) h2).symm
  rw [← p1soG_chain' ψ v z w, ← (p1soG_par hψ v).holo, hch, hch]
  generalize p1soDp ψ (p1soG ψ v z) w = w'
  by_cases hv : v = 0
  · subst hv
    have h2 : u ∘ p1soG ψ 0 = A.φ := funext h0
    rw [h2, h0]; exact (A.holo z w').symm
  · have h2 : u ∘ p1soG ψ v = fun _ => c := funext (h1 v hv)
    have h3 : p1soDs (u ∘ p1soG ψ v) z = 0 := by rw [h2]; exact mfderiv_const
    rw [h3]; simp

/-- **The map has the class `[ℙ¹]`.** -/
theorem p1soG_class (hψ : P1soPsiHol ψ) (h0 : ∀ z, u (p1soG ψ 0 z) = A.φ z)
    (h1 : ∀ v, v ≠ 0 → ∀ z, u (p1soG ψ v z) = c) : P1soClass X u := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hu := p1soG_hol hψ h0 h1
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  have hcomp : ∀ v, X.area omS2 u ((p1soCE hψ v).out) = X.area omS2 u (p1soG ψ v (pt 0)) :=
    fun v => p1so_area_congr_comp (p1so_out_comp _)
  rw [P1soClass, finsum_eq_sum_of_fintype, ← (p1soCE hψ).sum_comp, Fin.sum_univ_succ, hcomp,
    Finset.sum_eq_zero fun v _ => ?_, add_zero]
  · -- the main component
    set x₀ := p1soG ψ 0 (pt 0) with hx₀
    set C := connectedComponent x₀ with hC
    have hCo : IsOpen C := isOpen_connectedComponent
    have hr : range (p1soG ψ 0) = C := (p1soG_par hψ 0).range_eq
    have hi : InjOn u C := by
      rw [← hr]
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
      rw [h0, h0] at h
      rw [LeftInverse.injective A.left h]
    have him : u '' C = univ := by
      rw [← hr, ← range_comp, show u ∘ p1soG ψ 0 = A.φ from funext h0]
      exact (RightInverse.surjective A.right).range_eq
    have hN : ∀ y ∈ C, P1soNC X u y := fun y hy => by
      refine (p1so_local hu y).resolve_left fun h => ?_
      have : (𝓝[≠] y).NeBot := p1so_neBot X y
      obtain ⟨y', h2, h3⟩ := (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds
        (inter_mem h (hCo.mem_nhds hy))) (self_mem_nhdsWithin (s := ({y}ᶜ : Set X.S)))).exists
      exact h3 (hi h2.2 hy h2.1)
    let _ : MeasurableSpace X.S := borel X.S
    have : BorelSpace X.S := ⟨rfl⟩
    obtain ⟨ρ, s, hsupp, hρ1, hsum⟩ := p1na_surfaceIntegral_eq_sum X
    have e1 := p1so_Nu_component hu ρ s hsupp hsum x₀
    have e2 := p1so_Nu_inj hu ρ s hsupp hρ1 hCo hi hN (B := univ) MeasurableSet.univ
    rw [preimage_univ, inter_univ, inter_univ, him, e1, p1so_sig_univ] at e2
    have hge := p1so_area_ge hu x₀ hN
    have hA := p1soA_pos
    exact (ENNReal.ofReal_eq_ofReal_iff (hA.le.trans hge) hA.le).1 e2
  · rw [hcomp]
    refine p1so_area_const _ fun y hy => ?_
    rw [← (p1soG_par hψ v.succ).range_eq] at hy
    obtain ⟨z, rfl⟩ := hy
    rw [h1 _ (Fin.succ_ne_zero v), h1 _ (Fin.succ_ne_zero v)]

/-- `du ∘ j = j ∘ du` at `y` gives `∂̄_{jStd} u = 0` at `y`. -/
theorem p1so_dbar_of_holo {y : X.S} (h : P1soHoloAt X u y) : X.dbar jStd u y = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  change (1 / 2 : ℝ) • (p1soDu X u y v + jStdMap (u y) (p1soDu X u y (X.j.J y v))) = 0
  have hJJ : ∀ (q : S2) (w : E2), jStdMap q (jStdMap q w) = -w := fun q w => by
    have := congrArg (fun L => L w) (jStdMap_sq q)
    simpa using this
  rw [h, hJJ, add_neg_cancel, smul_zero]

end Sph

/-! ## 3. The normal forms are the solutions -/

section Conv

variable {k : ℕ} {δ : ℝ} {α : StableMap omS2 3 k δ}

/-- **The solutions**: holomorphic, of arithmetic genus zero and of the class `[ℙ¹]`. -/
structure P1soSol (α : StableMap omS2 3 k δ) : Prop where
  holo : α.IsHolomorphic jStd
  genus : α.dom.arithGenus = 0
  cls : P1soClass α.dom α.u

lemma p1so_sol_of_psi {n : ℕ} (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S (NTSph n) ∞)
    (hψ : P1soPsiHol ψ) (hn : α.dom.nodes.ncard = n) {A : HolAutS2} {c : S2}
    (h0 : ∀ z, α.u (p1soG ψ 0 z) = A.φ z) (h1 : ∀ v, v ≠ 0 → ∀ z, α.u (p1soG ψ v z) = c) :
    P1soSol α ∧ P1soGhost α := by
  refine ⟨⟨fun y => p1so_dbar_of_holo ((p1soG_hol hψ h0 h1).holo y), p1soG_genus hψ hn,
    p1soG_class hψ h0 h1⟩, fun x _ => ?_⟩
  obtain ⟨v, z, rfl⟩ := p1soG_exists ψ x
  have h := p1soG_par hψ v
  exact ⟨_, h.smooth, h.inj, h.range_eq.trans (p1soK_eq'.1 (p1soG_comp_mk hψ v z)).symm, h.dinj,
    h.holo⟩

lemma p1so_iso_ncard {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) :
    X.nodes.ncard = Y.nodes.ncard := by
  rw [← f.nodes]
  exact (ncard_image_of_injective _ (Sym2.map.injective f.φ.injective)).symm

lemma p1so_sol_two {Y : NodalSurface 3} (f : α.dom.Iso Y)
    (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S (NTSph 1) ∞) (hψ : P1soPsiHol ψ)
    (hY : Y.nodes.ncard = 1) (c : p1Conf3) (hc : ∀ x, p1NCentreU c (ψ x) = α.u x) :
    P1soSol α ∧ P1soGhost α := by
  obtain ⟨U, hU⟩ : ∃ U : NTSph 1 → S2, U = p1NCentreU c := ⟨_, rfl⟩
  have hc' : ∀ x, U (ψ x) = α.u x := fun x => by rw [hU]; exact hc x
  have hU0 : ∀ z, U (NTSph.comp 1 0 z) = (p1MobAut c).φ z := fun z => by rw [hU]; rfl
  have hU1 : ∀ z, U (NTSph.comp 1 1 z) = p1Pt c 2 := fun z => by rw [hU]; exact p1NCentreU_inr c z
  have h0 : ∀ z, α.u (p1soG ψ 0 z) = (p1MobAut c).φ z := fun z => by
    rw [← hc', p1soG_psi, hU0]
  have h1 : ∀ v, v ≠ 0 → ∀ z, α.u (p1soG ψ v z) = p1Pt c 2 := fun v hv z => by
    have hv1 : v = 1 := by
      revert v; decide
    rw [← hc', p1soG_psi, hv1, hU1]
  exact p1so_sol_of_psi ψ hψ ((p1so_iso_ncard f).trans hY) h0 h1

/-- **The normal forms are solutions**, and their ghosts are standard spheres. -/
theorem p1so_sol_of_nf (h : P1ClsNF α ∨ P1ClsDNF α) : P1soSol α ∧ P1soGhost α := by
  rcases h with (⟨p, f, hf⟩ | ⟨s, c, f, hf⟩) | (⟨l, κ, hL, c, f, hf⟩ | ⟨m, c, f, hf⟩)
  · refine p1so_sol_of_psi (n := 0) f.φ f.holo ((p1so_iso_ncard f).trans (ncard_empty _))
      (A := p1MobAut p) (c := pt 0) (fun z => ?_)
      fun v hv => absurd (Subsingleton.elim (α := Fin 1) v 0) hv
    rw [← hf]; exact congrArg (p1Mob p) (p1soG_psi (k := 0) f.φ 0 z)
  · exact p1so_sol_two f f.φ f.holo (ncard_singleton _) c hf
  · exact p1so_sol_two f f.φ f.holo (ncard_singleton _) c hf
  · have hN : (chain3Dom (p1cdTau m)).nodes.ncard = 2 := by
      change chain3.X.nodes.ncard = 2
      rw [chain3_nodes]
      refine ncard_pair (α := Sym2 (NTSph 2)) fun h => ?_
      have h1 : NTSph.comp 2 0 (pt 2) ∈
          s(NTSph.comp 2 1 (-pt 2), NTSph.comp 2 2 (pt 2)) := by
        rw [← h]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.1 h1 with h2 | h2
      · exact absurd (NTSph.comp_inj.1 h2).1 (by decide)
      · exact absurd (NTSph.comp_inj.1 h2).1 (by decide)
    refine p1so_sol_of_psi (n := 2) f.φ f.holo ((p1so_iso_ncard f).trans hN)
      (A := p1MobAut c) (c := p1Pt c 2) (fun z => ?_) fun v hv z => ?_
    · rw [← hf]
      refine (congrArg (fun y => p1Mob c (ntCentre3.fold y)) (p1soG_psi (k := 2) f.φ 0 z)).trans ?_
      exact congrArg (p1Mob c) ((ntCentre3.fold_comp_apply 0 z).trans
        (congrFun (NTCentre.std_u_main (Finset.mem_singleton_self 0)) z))
    · rw [← hf, ← p1Mob_eval c 2]
      refine (congrArg (fun y => p1Mob c (ntCentre3.fold y)) (p1soG_psi (k := 2) f.φ v z)).trans ?_
      exact congrArg (p1Mob c) (ntCentre3.fold_ghost (p1cls_notMem_main hv) _)

/-- **The solutions with standard ghosts are exactly the maps in normal form.** -/
theorem p1so_nf_iff (hk : 3 ≤ k) :
    P1soSol α ∧ P1soGhost α ↔ P1ClsNF α ∨ P1ClsDNF α :=
  ⟨fun h => p1so_nf hk h.1.holo h.1.genus h.1.cls h.2, p1so_sol_of_nf⟩

end Conv

end GWMemoir
