import GWMemoir.P1Prop25
import GWMemoir.P1Cls4

/-!
# Limits of sequences of stable maps on spheres, and nodal stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (uniqueness of
limits).  A sequence of stable maps on marked spheres `(S², w_n)` with maps `U_n` has a limit with
two or three components (`P1pqT1`, `P1pqT2`, `GWMemoir.P1Prop21`).  A nodal stable map `α` *is*
such a limit when its domain, marked points and map are those of the components
(`P1pqSh1`, `P1pqSh2`), written `P1pqNod l U w α`.

## Main results

* `p1pqIso1`, `p1pqIso2`: isomorphisms of the two nodal domains from automorphisms of the
  components;
* **`p1pq_nod_nod`**: two nodal stable maps that are limits of isomorphic sequences are isomorphic;
* **`p1pq_nod_T0`**: a sequence with a nodal limit has no limit with one component;
* `P1pqRead`, `p1pq_read_iso`: the isomorphisms of stable maps on marked spheres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

variable {l : Ultrafilter ℕ} {d : ℝ}

/-! ## 1. Isomorphisms of the nodal domains -/

/-- `φ ⊔ ψ` on two spheres. -/
def p1pqSumD (φ ψ : HolAutS2) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) twoSpheres.S twoSpheres.S ∞ :=
  Diffeomorph.sumCongr (p1MAutDiffeo φ) (p1MAutDiffeo ψ)

/-- **`φ ⊔ ψ` as an isomorphism of two spheres joined at `e₂ ∼ e₂`**, if `φ, ψ` fix `e₂` and
carry the marked points to the marked points. -/
def p1pqIso1 {z z' : Fin 3 → twoSpheres.S} {hz hn hz' hn'} (φ ψ : HolAutS2)
    (hφ : φ.φ (pt 2) = pt 2) (hψ : ψ.φ (pt 2) = pt 2)
    (hm : ∀ i, p1pqSumD φ ψ (z i) = z' i) :
    (twoSpheres.setMarked z hz hn).Iso (twoSpheres.setMarked z' hz' hn') where
  φ := p1pqSumD φ ψ
  holo := by
    rintro (x | x)
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (p1MAutDiffeo φ)
          (p1MAutDiffeo ψ)) (Sum.inl x)).comp (jStdMap x) =
        (jStdMap (φ.φ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
          (Diffeomorph.sumCongr (p1MAutDiffeo φ) (p1MAutDiffeo ψ)) (Sum.inl x))
      rw [nodeProp24_mfderiv_sum_inl]
      exact ContinuousLinearMap.ext fun w => (φ.holo x w).symm
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (p1MAutDiffeo φ)
          (p1MAutDiffeo ψ)) (Sum.inr x)).comp (jStdMap x) =
        (jStdMap (ψ.φ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
          (Diffeomorph.sumCongr (p1MAutDiffeo φ) (p1MAutDiffeo ψ)) (Sum.inr x))
      rw [nodeProp24_mfderiv_sum_inr]
      exact ContinuousLinearMap.ext fun w => (ψ.holo x w).symm
  marked := hm
  nodes := by
    have e : ∀ x y : S2, x = pt 2 → y = pt 2 →
        (s(Sum.inl x, Sum.inr y) : Sym2 S22) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := by
      rintro x y rfl rfl; rfl
    refine (image_singleton (f := Sym2.map (p1pqSumD φ ψ))
      (a := (s(Sum.inl (pt 2), Sum.inr (pt 2)) : Sym2 S22))).trans ?_
    exact congrArg (fun q : Sym2 S22 => ({q} : Set (Sym2 S22))) (e _ _ hφ hψ)

/-- `φ₀ ⊔ φ₁ ⊔ φ₂` on the chain. -/
def p1pqChainD (φ : Fin 3 → HolAutS2) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) chain3.X.S chain3.X.S ∞ :=
  Diffeomorph.sumCongr (p1MAutDiffeo (φ 0)) (Diffeomorph.sumCongr (p1MAutDiffeo (φ 1))
    (p1MAutDiffeo (φ 2)) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NTSph 1) (NTSph 1) ∞)

lemma p1pqChainD_comp (φ : Fin 3 → HolAutS2) (v : Fin (chain3.k + 1)) (z : S2) :
    p1pqChainD φ (NTSph.comp chain3.k v z) = NTSph.comp chain3.k v ((φ v).φ z) := by
  fin_cases v <;> rfl

lemma p1pqChainD_holo (φ : Fin 3 → HolAutS2) (x : chain3.X.S) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1pqChainD φ) x).comp (chain3.X.j.J x) =
      (chain3.X.j.J (p1pqChainD φ x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1pqChainD φ) x) := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
  set g : S2 → S2 := (φ v).φ with hg
  have hcomp : (p1pqChainD φ : chain3.X.S → chain3.X.S) ∘ NTSph.comp chain3.k v =
      NTSph.comp chain3.k v ∘ g :=
    funext fun z => p1pqChainD_comp φ v z
  have hgd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g z :=
    ((φ v).smooth_φ z).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NTSph.comp chain3.k v) (g z) :=
    (NTSph.contMDiff_comp chain3.k v (g z)).mdifferentiableAt (by simp)
  have hD : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1pqChainD φ) (NTSph.comp chain3.k v z) :
      E2 →L[ℝ] E2) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g z := by
    rw [NTSph.mfderiv_comp_eq, hcomp, mfderiv_comp z hcd hgd, p1cls_mfderiv_comp]
    rfl
  have hJ : ∀ w : S2, chain3.X.j.J (NTSph.comp chain3.k v w) = jStdMap w := fun w =>
    NTSph.ntJ_comp chain3.k v w
  rw [hD, p1pqChainD_comp, hJ, hJ]
  exact ContinuousLinearMap.ext fun w => ((φ v).holo z w).symm

/-- **`φ₀ ⊔ φ₁ ⊔ φ₂` as an isomorphism of chains.** -/
def p1pqIso2 {z z' : Fin 3 → chain3.X.S} {hz hn hz' hn'} (φ : Fin 3 → HolAutS2)
    (h0 : (φ 0).φ (pt 2) = pt 2) (h1 : (φ 1).φ (pt 2) = pt 2) (h1' : (φ 1).φ (-pt 2) = -pt 2)
    (h2 : (φ 2).φ (pt 2) = pt 2) (hm : ∀ i, p1pqChainD φ (z i) = z' i) :
    (chain3.X.setMarked z hz hn).Iso (chain3.X.setMarked z' hz' hn') where
  φ := p1pqChainD φ
  holo x := p1pqChainD_holo φ x
  marked := hm
  nodes := by
    change Sym2.map (p1pqChainD φ) '' chain3.X.nodes = chain3.X.nodes
    have h : ∀ p ∈ chain3.X.nodes, Sym2.map (p1pqChainD φ) p = p := by
      intro p hp
      rw [chain3_nodes] at hp
      rcases hp with rfl | rfl
      · change s(p1pqChainD φ (NTSph.comp chain3.k 0 (pt 2)),
            p1pqChainD φ (NTSph.comp chain3.k 1 (pt 2))) =
          s(NTSph.comp chain3.k 0 (pt 2), NTSph.comp chain3.k 1 (pt 2))
        rw [p1pqChainD_comp, p1pqChainD_comp]
        exact congrArg₂ (fun x y => s(NTSph.comp chain3.k 0 x, NTSph.comp chain3.k 1 y)) h0 h1
      · change s(p1pqChainD φ (NTSph.comp chain3.k 1 (-pt 2)),
            p1pqChainD φ (NTSph.comp chain3.k 2 (pt 2))) =
          s(NTSph.comp chain3.k 1 (-pt 2), NTSph.comp chain3.k 2 (pt 2))
        rw [p1pqChainD_comp, p1pqChainD_comp]
        exact congrArg₂ (fun x y => s(NTSph.comp chain3.k 1 x, NTSph.comp chain3.k 2 y)) h1' h2
    rw [Set.image_congr h, Set.image_id']

/-! ## 2. Nodal stable maps with given components -/

/-- **The stable map `α` has the two components `(S², u_false)`, `(S², u_true)`** joined at `e₂`,
and its marked points are those of `L` off the node. -/
def P1pqSh1 (α : StableMap omS2 3 3 d) (u : Bool → S2 → S2) (L : Bool → Fin 3 → S2) : Prop :=
  ∃ (z : Fin 3 → twoSpheres.S) (hz : Injective z) (hn : ∀ i, ∀ p ∈ twoSpheres.nodes, z i ∉ p),
    α.dom = twoSpheres.setMarked z hz hn ∧
      HEq α.u (Sum.elim (u false) (u true) : twoSpheres.S → S2) ∧
      ∀ i, (L false i = pt 2 ∧ z i = Sum.inr (L true i)) ∨
        (L true i = pt 2 ∧ z i = Sum.inl (L false i))

/-- **The stable map `α` has the three components `(S², u_v)` of the chain**, the marked point `s`
on the middle one and the others on the last one. -/
def P1pqSh2 (α : StableMap omS2 3 3 d) (u : Fin 3 → S2 → S2) (L : Fin 3 → Fin 3 → S2)
    (s : Fin 3) : Prop :=
  ∃ (z : Fin 3 → chain3.X.S) (hz : Injective z) (hn : ∀ i, ∀ p ∈ chain3.X.nodes, z i ∉ p)
    (V : chain3.X.S → S2), α.dom = chain3.X.setMarked z hz hn ∧ HEq α.u V ∧
      (∀ (v : Fin 3) x, V (NTSph.comp chain3.k v x) = u v x) ∧
      z s = NTSph.comp chain3.k 1 (L 1 s) ∧ ∀ i, i ≠ s → z i = NTSph.comp chain3.k 2 (L 2 i)

/-- **The nodal stable map `α` is the limit of `(S², w_n, U_n)`.** -/
def P1pqNod (l : Ultrafilter ℕ) (U : ℕ → S2 → S2) (w : ℕ → Fin 3 → S2)
    (α : StableMap omS2 3 3 d) : Prop :=
  (∃ P : P1pqT1 l U w, P1pqSh1 α P.P.u P.P.lim) ∨
    ∃ P : P1pqT2 l U w, P1pqSh2 α P.P.u P.P.lim P.s ∧ P.P.nd 1 = pt 2 ∧ P.nC = -pt 2

variable {α α' : StableMap omS2 3 3 d}

lemma p1pq_sh1_iso {u u' : Bool → S2 → S2} {L L' : Bool → Fin 3 → S2} (h : P1pqSh1 α u L)
    (h' : P1pqSh1 α' u' L') (φ : Bool → HolAutS2) (h2 : ∀ v, (φ v).φ (pt 2) = pt 2)
    (hu : ∀ v z, u v z = u' v ((φ v).φ z)) (hL : ∀ v i, (φ v).φ (L v i) = L' v i)
    (hs : ∀ i, ¬ (L' false i = pt 2 ∧ L' true i = pt 2)) : Nonempty (α.Iso α') := by
  obtain ⟨z, hz, hn, hd, hU, hm⟩ := h
  obtain ⟨z', hz', hn', hd', hU', hm'⟩ := h'
  obtain ⟨dom, v, _, _, _, _, _, _⟩ := α
  obtain ⟨dom', v', _, _, _, _, _, _⟩ := α'
  dsimp only at hd hU hd' hU'
  subst hd hd'
  obtain rfl := eq_of_heq hU
  obtain rfl := eq_of_heq hU'
  refine ⟨⟨p1pqIso1 (φ false) (φ true) (h2 _) (h2 _) fun i => ?_, ?_⟩⟩
  · rcases hm i with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have e1' : L' false i = pt 2 := by rw [← hL, e1, h2]
      rcases hm' i with ⟨-, e3⟩ | ⟨e4, -⟩
      · rw [e2, e3, ← hL]; rfl
      · exact absurd ⟨e1', e4⟩ (hs i)
    · have e1' : L' true i = pt 2 := by rw [← hL, e1, h2]
      rcases hm' i with ⟨e4, -⟩ | ⟨-, e3⟩
      · exact absurd ⟨e4, e1'⟩ (hs i)
      · rw [e2, e3, ← hL]; rfl
  · rintro (x | x)
    · exact (hu false x).symm
    · exact (hu true x).symm

lemma p1pq_sh2_iso {u u' : Fin 3 → S2 → S2} {L L' : Fin 3 → Fin 3 → S2} {s : Fin 3}
    (h : P1pqSh2 α u L s) (h' : P1pqSh2 α' u' L' s) (φ : Fin 3 → HolAutS2)
    (h0 : (φ 0).φ (pt 2) = pt 2) (h1 : (φ 1).φ (pt 2) = pt 2) (h1' : (φ 1).φ (-pt 2) = -pt 2)
    (h2 : (φ 2).φ (pt 2) = pt 2)
    (hu : ∀ v z, u v z = u' v ((φ v).φ z)) (hL : ∀ v i, (φ v).φ (L v i) = L' v i) :
    Nonempty (α.Iso α') := by
  obtain ⟨z, hz, hn, V, hd, hU, hV, hm, hm2⟩ := h
  obtain ⟨z', hz', hn', V', hd', hU', hV', hm', hm2'⟩ := h'
  obtain ⟨dom, v, _, _, _, _, _, _⟩ := α
  obtain ⟨dom', v', _, _, _, _, _, _⟩ := α'
  dsimp only at hd hU hd' hU'
  subst hd hd'
  obtain rfl := eq_of_heq hU
  obtain rfl := eq_of_heq hU'
  refine ⟨⟨p1pqIso2 φ h0 h1 h1' h2 fun i => ?_, fun x => ?_⟩⟩
  · by_cases hi : i = s
    · rw [hi, hm, hm', ← hL]; exact p1pqChainD_comp φ 1 _
    · rw [hm2 i hi, hm2' i hi, ← hL]; exact p1pqChainD_comp φ 2 _
  · obtain ⟨v, y, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
    change v' (p1pqChainD φ (NTSph.comp chain3.k v y)) = _
    rw [p1pqChainD_comp]
    exact (hV' v _).trans ((hu v y).symm.trans (hV v y).symm)

/-! ## 3. Uniqueness of the limits -/

section Uniq

variable {U U' : ℕ → S2 → S2} {w w' : ℕ → Fin 3 → S2} {χ : ℕ → HolAutS2}

/-- **Two nodal limits of isomorphic sequences are isomorphic.** -/
theorem p1pq_nod_nod (h : P1pqNod l U w α) (h' : P1pqNod l U' w' α')
    (hU : ∀ n y, U n y = U' n ((χ n).φ y)) (hw : ∀ n i, (χ n).φ (w n i) = w' n i) :
    Nonempty (α.Iso α') := by
  have hr := p1pq_rev hU hw
  rcases h with ⟨P, hP⟩ | ⟨P, hP, hPA, hPC⟩ <;> rcases h' with ⟨Q, hQ⟩ | ⟨Q, hQ, hQA, hQC⟩
  · obtain ⟨φ, h2, hu, hL⟩ := p1pq_T1_T1 P Q hU hw
    refine p1pq_sh1_iso hP hQ φ h2 hu hL fun i hi => ?_
    rcases Q.side i with h | h
    · exact h.2 hi.2
    · exact h.1 hi.1
  · exact (p1pq_T1_T2 P Q hU hw).elim
  · exact (p1pq_T1_T2 Q P (χ := fun n => (χ n).symm) hr.1 hr.2).elim
  · obtain ⟨hs, φ, h0, h1, h1', h2, hu, hL⟩ := p1pq_T2_T2 P Q hU hw
    rw [← hs] at hQ
    rw [hPA, hQA] at h1
    rw [hPC, hQC] at h1'
    exact p1pq_sh2_iso hP hQ φ h0 h1 h1' h2 hu hL

/-- **A sequence with a nodal limit is not isomorphic to one with a limit on one sphere.** -/
theorem p1pq_nod_T0 (h : P1pqNod l U w α) (Q : P1pqT0 l U' w')
    (hU : ∀ n y, U n y = U' n ((χ n).φ y)) (hw : ∀ n i, (χ n).φ (w n i) = w' n i) : False := by
  rcases h with ⟨P, -⟩ | ⟨P, -⟩
  · exact p1pq_T1_T0 P Q hU hw
  · exact p1pq_T2_T0 P Q hU hw

end Uniq

/-! ## 4. Stable maps on marked spheres -/

/-- **The stable map `α` is `(S², w, U)`**, without nodes. -/
def P1pqRead (α : StableMap omS2 3 3 d) (U : S2 → S2) (w : Fin 3 → S2) : Prop :=
  ∃ hw : Injective w, α.dom = p1nmSph w hw ∧ HEq α.u U

/-- **The isomorphisms of stable maps on marked spheres** are holomorphic automorphisms. -/
theorem p1pq_read_iso {U U' : S2 → S2} {w w' : Fin 3 → S2} (h : P1pqRead α U w)
    (h' : P1pqRead α' U' w') (f : α.Iso α') :
    ∃ χ : HolAutS2, (∀ y, U y = U' (χ.φ y)) ∧ ∀ i, χ.φ (w i) = w' i := by
  obtain ⟨hw, hd, hu⟩ := h
  obtain ⟨hw', hd', hu'⟩ := h'
  obtain ⟨dom, v, _, _, _, _, _, _⟩ := α
  obtain ⟨dom', v', _, _, _, _, _, _⟩ := α'
  dsimp only at hd hu hd' hu'
  subst hd hd'
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hu'
  refine ⟨{ φ := f.φ.φ
            ψ := f.φ.φ.symm
            smooth_φ := f.φ.φ.contMDiff
            smooth_ψ := f.φ.φ.symm.contMDiff
            left := f.φ.φ.symm_apply_apply
            right := f.φ.φ.apply_symm_apply
            holo := fun y v => (congrArg (fun L => L v) (f.φ.holo y)).symm },
    fun y => (f.comm y).symm, fun i => f.φ.marked i⟩

end GWMemoir
