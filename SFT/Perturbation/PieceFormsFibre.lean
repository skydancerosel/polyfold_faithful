import SFT.Perturbation.PieceFormsRead
import SFT.Perturbation.CollarExistsInput
import SFT.Building.BundleTransitionFibres

/-!
# A vector which reads a form gives a point of the fibre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 14; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6; blueprint for the consistent perturbations, D1.7 (κ4).

Let `X` be a chart with the data for the bundle of forms, and `v` a form on the surface before gluing which reads a function `θ` along `Ψ(x)` (`ReadsOn`). No regularity of `θ` is assumed; it follows from that of `v`.

* `hatOp_eq_of_reads`: `ρ_a v = v` at the points with `s < R/2 + 1`, since on the necks the two values of `v` belong to the same value of `θ`.
* `ChartData.FormData.formOf_of_reads`: `ρ_a v` lies in the fibre over `x`, and its form along `Ψ(x)` is `θ`.
* **`ChartData.FormData.exists_fibreOp`**: the operators `P(x) = ρ_{a(x)}`, sc-smooth in `x` for both filtrations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem SFT.Perturbation

/-! ## 1. The hat retraction of a form which is given on the glued surface -/

section Hat

variable {S : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {W : EndSystem S}
  {I : Type} [Fintype I] {N : W.Necks I} (𝔊 : NeckSide N) {ι : Type} [Fintype ι] (e : F ≃L[ℝ] (ι → ℝ)) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **`ρ_a v = v` at the points with `s < R/2 + 1`**, if `v` reads a form on the glued surface there. -/
theorem hatOp_eq_of_reads {v : (W.cform hJ 2 le_rfl) 0} {ζ : 𝔊.S₁.S → E2 →L[ℝ] F}
    (h : ∀ y ∉ W.pts, y ∈ 𝔊.mid → ∀ w, (EndBundle.const W J₀ hJ).ev le_rfl 0 y v (shiftJ S.j 𝔊.κ y w) = ζ (𝔊.π y) (𝔊.Dπ y w)) {y : S.S} (hy : y ∉ W.pts) (hm : y ∈ 𝔊.mid) :
    (EndBundle.const W J₀ hJ).ev le_rfl 0 y (N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ 𝔊.a 0 v) = (EndBundle.const W J₀ hJ).ev le_rfl 0 y v := by
  have ha := 𝔊.ha
  by_cases hac : y ∈ N.active 𝔊.a
  swap
  · exact N.hatOp_off (B := EndBundle.const W J₀ hJ) (hℓ := le_rfl) (e := e) (hβ := hβ) 𝔊.a 0 v hac
  obtain ⟨i, hi, hb⟩ := mem_iUnion₂.1 hac
  obtain ⟨b, hb⟩ : ∃ b, y ∈ N.disc (i, b) := hb.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have hR := EndSystem.ten_lt ha hi
  obtain ⟨⟨s, t⟩, hp, rfl⟩ := N.exists_polar (q := (i, b)) hb fun h => hy (h ▸ N.mem _)
  have hp : 0 ≤ s := hp
  have hs : s < glLength (𝔊.a i) / 2 + 1 := (Necks.polar_mem_below (p := (s, t)) hi b hp (Necks.NeckGluing.mid_pos ha)).1 hm
  have h1 := (N.hat_neck hJ e hβ ha hi b v (t := t) hp).1 (by linarith)
  rw [hβ.one_of_le _ (by linarith), one_smul] at h1
  have h2 : N.hatPlus β 𝔊.a i b (fun y => (EndBundle.const W J₀ hJ).ev le_rfl 0 y v) s t = N.neckVal (i, b) (fun y => (EndBundle.const W J₀ hJ).ev le_rfl 0 y v) (s, t) := by
    unfold Necks.hatPlus
    by_cases h3 : glLength (𝔊.a i) - s < glLength (𝔊.a i) / 2 + 1
    · have h4 : 0 ≤ glLength (𝔊.a i) - s := by linarith
      have h5 : 0 < s := by linarith
      have h6 : s < glLength (𝔊.a i) := by linarith
      have n1 := (N.disk (i, !b)).polar_notMem (p := (glLength (𝔊.a i) - s, glTwist (𝔊.a i) - t)) h4
      have n2 : S.polar (N.φ (i, !b)) (glLength (𝔊.a i) - s, glTwist (𝔊.a i) - t) ∈ 𝔊.mid := (Necks.polar_mem_below (p := (glLength (𝔊.a i) - s, glTwist (𝔊.a i) - t)) hi (!b) h4 (Necks.NeckGluing.mid_pos ha)).2 h3
      have e1 := h _ n1 n2 (S.ds (N.φ (i, !b)) (S.polar (N.φ (i, !b)) (glLength (𝔊.a i) - s, glTwist (𝔊.a i) - t)))
      have e2 := h _ hy hm (S.ds (N.φ (i, b)) (S.polar (N.φ (i, b)) (s, t)))
      rw [𝔊.G.shift_polar hi (!b) (p := (glLength (𝔊.a i) - s, glTwist (𝔊.a i) - t)) h4] at e1
      rw [𝔊.G.shift_polar hi b (p := (s, t)) hp] at e2
      have e3 : N.neckVal (i, !b) (fun y => (EndBundle.const W J₀ hJ).ev le_rfl 0 y v) (glLength (𝔊.a i) - s, glTwist (𝔊.a i) - t) = -N.neckVal (i, b) (fun y => (EndBundle.const W J₀ hJ).ev le_rfl 0 y v) (s, t) := by
        refine e1.trans (Eq.trans ?_ (congrArg Neg.neg e2.symm))
        have k1 := 𝔊.G.tm_ds ha hi b (t := t) h5 h6
        have k2 := 𝔊.G.glue i hi b s t h5 h6
        have k3 : ∀ {x x' : 𝔊.S₁.S} (_ : x' = x) (w : E2), ζ x' (-w) = -ζ x w := by rintro x _ rfl w; exact map_neg _ _
        exact (congrArg (ζ _) k1).trans (k3 k2.symm _)
      rw [e3, smul_neg, sub_neg_eq_add, ← add_smul]
      have := hβ.symm (s - glLength (𝔊.a i) / 2)
      rw [add_comm, this, one_smul]
    · have k1 : 1 ≤ -(s - glLength (𝔊.a i) / 2) := by linarith
      rw [hβ.zero_of_ge k1, zero_smul, sub_zero, hβ.one_of_le (s - glLength (𝔊.a i) / 2) (by linarith), one_smul]
  rw [h2] at h1
  have hd := N.disk (i, b)
  have k0 : N.φ (i, b) (S.polar (N.φ (i, b)) (s, t)) ≠ 0 := by rw [hd.apply_polar (p := (s, t)) hp]; exact expPolar_ne_zero _
  rw [← EndBundle.antiForm_eq ((EndBundle.const W J₀ hJ).ev_mem_forms (N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ 𝔊.a 0 v)).1 hy hd.hol (hd.polar_mem (p := (s, t)) hp) k0,
    ← EndBundle.antiForm_eq ((EndBundle.const W J₀ hJ).ev_mem_forms v).1 hy hd.hol (hd.polar_mem (p := (s, t)) hp) k0]
  exact congrArg _ h1

end Hat

/-! ## 2. The fibre -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

namespace ChartData.FormData

variable {X : ChartData δ}

set_option maxHeartbeats 800000 in
/-- **If `v` reads `θ` along `Ψ(x)`, then `ρ_a v` lies in the fibre over `x`, and its form is `θ`** off the punctures and nodal points. At these points the form is zero. -/
theorem formOf_of_reads (D : X.FormData) {x : X.Sp 0} (hx : x ∈ X.O) (h : X.toFam.Nice x) {v : X.Fm 0} {θ : (X.toFam.glued x h.mem).dom.S → E2 →L[ℝ] ℝ × E} (hv : ReadsOn X.toFam h X.L.emb univ v θ) :
    ∃ hf : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar x.1) 0 v ∈ D.model.fib ⟨x, hx⟩,
      (∀ t ∉ (X.toFam.side x h).W₁.pts, ∀ w, (D.formOf ⟨x, hx⟩ (hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar x.1) 0 v) hf).eval t w = θ t w) ∧
      ∀ t ∈ (X.toFam.side x h).W₁.pts, ∀ w, (D.formOf ⟨x, hx⟩ (hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar x.1) 0 v) hf).eval t w = 0 := by
  set 𝔊 := X.toFam.side x h
  set v₁ := hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar x.1) 0 v with hv₁
  have ha := hatPar_mem (mem_hatDom hx)
  have e1 : ∀ y ∉ X.toFam.Wt.pts, y ∈ 𝔊.mid → evF 0 y v₁ = evF 0 y v := fun y hy hm =>
    hatOp_eq_of_reads mulI_mulI 𝔊 (crdCx X.N) X.hβ (ζ := fun t => (embC X.L.emb J.Jtilde ((X.toFam.glued x h.mem).data.u t)).comp (θ t)) (fun y hy hm w => hv y (mem_univ _) hy hm w) hy hm
  have e2 : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar x.1) 0 v₁ = v₁ := X.Nk.hatOp_idem le_rfl (crdCx X.N) X.hβ (fun _ _ _ => rfl) ha 0 v
  -- the fibre
  have hf : v₁ ∈ D.model.fib ⟨x, hx⟩ := by
    refine (D.mem_fib_iff ⟨x, hx⟩ v₁).2 ?_
    have h1 := (glueForms_mem_iff X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO x) (mem_hatDom hx) (D.good x hx) (isBuilding hx) D.isCxProj (wAt_mem hx) (m := 0) v₁ e2).1 ?_
    · rwa [ScBanach.levelSub_zero] at h1
    · rw [ScBanach.levelSub_zero]
      intro ζ hζ w
      obtain ⟨y, hy, rfl⟩ := (𝔊.G.cover_mid ha).surj ζ
      obtain ⟨u, rfl⟩ := ((𝔊.G.cover_mid ha).tm_bijective hy).2 w
      have hyp : y ∉ X.toFam.Wt.pts := fun hp => hζ ((𝔊.G.pts y (𝔊.mid_subset hy)).2 hp)
      have h2 := isHatGlue_glueForms X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO x) (mem_hatDom hx) (D.good x hx) (isBuilding hx) v₁ y hy u
      have h3 : evF 0 y (hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar x.1) 0 v₁) = evF 0 y v := by rw [e2]; exact e1 y hyp hy
      have h4 := h2.trans ((congrArg (fun T : E2 →L[ℝ] Cx (RN X.N) => T _) h3).trans (hv y (mem_univ _) hyp hy u))
      refine (congrArg (D.Pr _) h4).trans (Eq.trans ?_ h4.symm)
      exact D.isCxProj.self _ _
  have key : ∀ y ∈ 𝔊.mid, ∀ u, embC X.L.emb J.Jtilde ((X.toFam.glued x h.mem).data.u (X.pr x y)) ((D.formOf ⟨x, hx⟩ v₁ hf).eval (X.pr x y) (𝔊.Dπ y u)) = evF 0 y v₁ (shiftJ X.Srf.j 𝔊.κ y u) := fun y hy u =>
    D.fibreEquiv_apply ⟨x, hx⟩ Building.isLevel_zero (Nat.zero_le 1) ⟨v₁, by rw [ScBanach.levelSub_zero]; exact hf⟩ hy u
  refine ⟨hf, fun t ht w => ?_, fun t ht w => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (𝔊.G.cover_mid ha).surj t
    obtain ⟨u, rfl⟩ := ((𝔊.G.cover_mid ha).tm_bijective hy).2 w
    have hyp : y ∉ X.toFam.Wt.pts := fun hp => ht ((𝔊.G.pts y (𝔊.mid_subset hy)).2 hp)
    refine embC_injective D.proper _ _ ((key y hy u).trans ?_)
    exact (congrArg (fun T : E2 →L[ℝ] Cx (RN X.N) => T _) (e1 y hyp hy)).trans (hv y (mem_univ _) hyp hy u)
  · obtain ⟨y, hy, rfl⟩ := (𝔊.G.cover_mid ha).surj t
    obtain ⟨u, rfl⟩ := ((𝔊.G.cover_mid ha).tm_bijective hy).2 w
    have hyp : y ∈ X.toFam.Wt.pts := (𝔊.G.pts y (𝔊.mid_subset hy)).1 ht
    refine embC_injective D.proper _ _ ((key y hy u).trans ?_)
    have h0 : evF 0 y v₁ = 0 := (EndBundle.ev_mem_forms _ v₁).1.zero y hyp
    exact (congrArg (fun T : E2 →L[ℝ] Cx (RN X.N) => T _) h0).trans (map_zero _).symm

/-- **The operators onto the fibres**: near the centre there are operators `P(x)`, sc-smooth in `x` on `{r ≥ 0}` for both filtrations, such that for every `v` which reads a function `θ` along `Ψ(x)`, with `θ = 0` at the punctures and nodal points, the point `P(x) v` lies in the fibre over `x`, and its form along `Ψ(x)` is `θ`. -/
theorem exists_fibreOp (D : X.FormData) : ∃ (N₀ : Set (X.Sp 0)) (P : X.Sp 0 → X.Fm 0 →L[ℝ] X.Fm 0), IsOpen N₀ ∧ X.center ∈ N₀ ∧ ScFibMap (E := X.Sp) (F := X.Fm) (F' := X.Fm) (N₀ ∩ {x | ∀ m, 0 ≤ x.1.1 m}) P ∧
    ∀ (x : X.Sp 0) (hx : x ∈ X.O) (h : X.toFam.Nice x) (v : X.Fm 0) (θ : (X.toFam.glued x h.mem).dom.S → E2 →L[ℝ] ℝ × E), (∀ t ∈ (X.toFam.side x h).W₁.pts, θ t = 0) → ReadsOn X.toFam h X.L.emb univ v θ →
      ∃ hf : P x v ∈ D.model.fib ⟨x, hx⟩, ∀ t w, (D.formOf ⟨x, hx⟩ (P x v) hf).eval t w = θ t w := by
  have o1 : IsOpen {x : X.Sp 0 | x.1 ∈ glueOpen X.hB} := (isOpen_glueOpen X.hB).preimage continuous_fst
  have r1 : IsRelOpenInQuadrant X.Sp {x | ∀ m, 0 ≤ x.1.1 m} ({x : X.Sp 0 | x.1 ∈ glueOpen X.hB} ∩ {x | ∀ m, 0 ≤ x.1.1 m}) := ⟨X.retr.relOpen.isPartialQuadrant, _, o1, rfl⟩
  have s1 : IsScSmooth (E := X.Sp) (F := ScBanach.const (X.Srf.nodes → ℂ)) ({x : X.Sp 0 | x.1 ∈ glueOpen X.hB} ∩ {x | ∀ m, 0 ≤ x.1.1 m}) fun x => hatPar x.1 := isScSmooth_hatPar_of r1.isScDomain (isScSmooth_id r1.isScDomain) fun p hp => hp.1
  obtain ⟨-, O, hO, hOe⟩ := r1.inter_preimage (continuousOn_of_isScSmooth s1) (isOpen_polydisc X.Srf.nodes)
  have hc : X.center ∈ O := by
    have : X.center ∈ O ∩ {x : X.Sp 0 | ∀ m, 0 ≤ x.1.1 m} := by
      rw [← hOe]; exact ⟨⟨(hatDom_subset X.hB (mem_hatDom X.center_mem)).1, r_nonneg X.center_mem⟩, hatPar_mem (mem_hatDom X.center_mem)⟩
    exact this.1
  have r2 : IsRelOpenInQuadrant X.Sp {x | ∀ m, 0 ≤ x.1.1 m} (O ∩ {x | ∀ m, 0 ≤ x.1.1 m}) := ⟨X.retr.relOpen.isPartialQuadrant, _, hO, rfl⟩
  have hsub : ∀ x ∈ O ∩ {x : X.Sp 0 | ∀ m, 0 ≤ x.1.1 m}, x ∈ {x : X.Sp 0 | x.1 ∈ glueOpen X.hB} ∩ {x | ∀ m, 0 ≤ x.1.1 m} ∧ hatPar x.1 ∈ polydisc X.Srf.nodes := fun x hx => by
    rw [← hOe] at hx; exact hx
  refine ⟨O, fun x => hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar x.1) 0, hO, hc, ?_, fun x hx h v θ h0 hv => ?_⟩
  · exact scFibMap_of_family r2 (isOpen_polydisc _) (X.Nk.isScFam_hatOp _ le_rfl (crdCx X.N) X.hβ) (IsScSmooth.of_subset r2.isScDomain (fun x hx => (hsub x hx).1) s1) fun x hx => (hsub x hx).2
  · obtain ⟨hf, h1, h2⟩ := D.formOf_of_reads hx h hv
    refine ⟨hf, fun t w => ?_⟩
    by_cases ht : t ∈ (X.toFam.side x h).W₁.pts
    · rw [h0 t ht]; exact h2 t ht w
    · exact h1 t ht w

end ChartData.FormData

end SFT
