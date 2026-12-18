import Polyfold.Chapter2.StrongBundle

/-!
# Restriction of the target of an sc-smooth map to an sc-subspace

HWZ, *Polyfold and Fredholm Theory I*, Definitions 1.1.6, 1.1.13–1.1.15 and p. 10, used for the
transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (Memoirs AMS 248, Lemmas 3.14–3.17):
the section part of a transition is first built as a map into the ambient sc-Banach space of
sections and then read in the sc-subspace `E_{u₀}`.

If `f : U → F` is sc^k on an open set `U` and takes values in an sc-subspace `A ⊆ F`, then the
same map read in `A` (with the induced sc-structure `A_m = A ∩ F_m`, `ScBanach.ofSubspace`) is
sc^k (**`isSck_scCod`**, **`isScSmooth_scCod`**).

The proof is by induction on `k`.  On level `0` the level maps are those of `f` with the target
restricted.  For `k + 1`, the derivative `Df(x)` of `f` at `x ∈ U₁` takes values in `A`
(difference quotients in the closed subspace `A`, then density of `E₁` in `E₀`), and the tangent
map `Tf` takes values in the sc-subspace `A¹ ⊕ A` of `TF = F¹ ⊕ F` (`tanSub`,
`isScSubspace_tanSub`); the tangent map of the restricted map is `Tf` read in `A¹ ⊕ A`, followed by
the sc-operator `(F.tangent).ofSubspace (A¹ ⊕ A) → (F.ofSubspace A).tangent` (`tanSubOp`), and the
induction hypothesis applies to `Tf`.
-/

set_option linter.unusedSectionVars false

open Set Filter Topology Function

noncomputable section

namespace GWMemoir

open Polyfold

section CodSub

variable {E F : ScBanach}

/-- The derivative of a map with values in a closed subspace, at an interior point, lies in the
subspace. -/
lemma nn34_hasFDerivAt_mem {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Submodule ℝ V} (hP : IsClosed (P : Set V)) {f : W → V} {L : W →L[ℝ] V} {a : W}
    (hf : HasFDerivAt f L a) (hev : ∀ᶠ a' in 𝓝 a, f a' ∈ P) (b : W) : L b ∈ P := by
  have hl : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have hf' : HasFDerivAt f L (a + (0 : ℝ) • b) := by rwa [zero_smul, add_zero]
  have hd := hf'.comp_hasDerivAt (0 : ℝ) hl
  have ht := hasDerivAt_iff_tendsto_slope.1 hd
  have hc : Tendsto (fun t : ℝ => a + t • b) (𝓝 0) (𝓝 a) := by
    have := hl.continuousAt.tendsto
    simpa using this
  have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), f (a + t • b) ∈ P := hc.eventually hev
  refine hP.mem_of_tendsto ht ?_
  have h0 : f (a + (0 : ℝ) • b) ∈ P := by
    rw [zero_smul, add_zero]; exact hev.self_of_nhds
  filter_upwards [nhdsWithin_le_nhds hev'] with t ht'
  rw [slope_def_module]
  exact P.smul_mem _ (P.sub_mem ht' h0)

/-- `HasFDerivWithinAt` into a subspace, from `HasFDerivWithinAt` of the values. -/
lemma nn34_hasFDerivWithinAt_subtype {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Submodule ℝ V} {f : W → P} {L : W →L[ℝ] P} {s : Set W} {a : W}
    (h : HasFDerivWithinAt (fun a' => (f a' : V)) (P.subtypeL.comp L) s a) :
    HasFDerivWithinAt f L s a := by
  rw [hasFDerivWithinAt_iff_tendsto] at h ⊢
  exact h

variable {A : Submodule ℝ (F 0)} (hA : F.IsScSubspace A)

open Classical in
/-- **A map read in the sc-subspace `A`**: `f x` as a point of `A` where `f x ∈ A`, `0`
elsewhere. -/
def scCod (f : E 0 → F 0) (x : E 0) : (F.ofSubspace hA) 0 :=
  (⟨if f x ∈ A then f x else 0, by
    rw [ScBanach.levelSub_zero]
    split_ifs with h
    · exact h
    · exact A.zero_mem⟩ : F.levelSub A 0)

open Classical in
lemma scCod_val {f : E 0 → F 0} {x : E 0} (h : f x ∈ A) : (scCod hA f x).1 = f x := by
  change (if f x ∈ A then f x else 0) = f x
  rw [if_pos h]

/-- The base inclusion of the subspace scale. -/
lemma nn34_toBase_val (m : ℕ) (y : (F.ofSubspace hA) m) :
    ((F.ofSubspace hA).toBase m y).1 = F.toBase m y.1 :=
  F.ofSubspaceScale_coe_toBase hA.isClosed m y

/-- The level maps of a map with values in `A`, read in `A`. -/
lemma nn34_levelMap {U : Set (E 0)} {f : E 0 → F 0} {g : E 0 → (F.ofSubspace hA) 0}
    (hf : IsSc0 E F U f) (hg : ∀ x ∈ U, (g x).1 = f x) {m : ℕ} {x : E m}
    (hx : x ∈ E.lvlSet U m) :
    ∃ hy : levelMap f m x ∈ F.levelSub A m, levelMap g m x = ⟨levelMap f m x, hy⟩ := by
  have e := hf.toBase_levelMap hx
  have hy : levelMap f m x ∈ F.levelSub A m := by
    rw [ScBanach.mem_levelSub, e, ← hg _ hx]
    exact (g _).2
  refine ⟨hy, levelMap_eq_of_toBase_eq (Subtype.ext ((nn34_toBase_val hA m _).trans ?_))⟩
  change F.toBase m (levelMap f m x) = _
  rw [e, hg _ hx]

/-- **Level `0`**: an sc⁰ map with values in `A`, read in `A`, is sc⁰. -/
lemma isSc0_scCod {U : Set (E 0)} {f : E 0 → F 0} {g : E 0 → (F.ofSubspace hA) 0}
    (hf : IsSc0 E F U f) (hg : ∀ x ∈ U, (g x).1 = f x) : IsSc0 E (F.ofSubspace hA) U g where
  mem_range m x hx := by
    obtain ⟨hy, e⟩ := nn34_levelMap hA hf hg hx
    refine ⟨⟨levelMap f m x, hy⟩, Subtype.ext ((nn34_toBase_val hA m _).trans ?_)⟩
    change F.toBase m (levelMap f m x) = _
    rw [hf.toBase_levelMap hx, hg _ hx]
  continuousOn m := by
    have hind : Topology.IsInducing (fun y : F.levelSub A m => (y : F m)) :=
      Topology.IsInducing.subtypeVal
    refine hind.continuousOn_iff.2 ((hf.continuousOn m).congr fun x hx => ?_)
    obtain ⟨hy, e⟩ := nn34_levelMap hA hf hg hx
    change (levelMap g m x).1 = levelMap f m x
    rw [e]

include hA in
/-- The derivative of an sc¹ map with values in `A` on an open set takes values in `A`. -/
lemma nn34_deriv_mem {U : Set (E 0)} (hU : IsOpen U) {f : E 0 → F 0}
    {D : E 1 → E 0 →L[ℝ] F 0} (hD : IsSc1With U f D) (hfA : ∀ x ∈ U, f x ∈ A)
    {x : E 1} (hx : x ∈ E.lvlSet U 1) (h : E 0) : D x h ∈ A := by
  have hO : IsOpen (E.lvlSet U 1) := E.isOpen_lvlSet hU 1
  have h1 : HasFDerivAt (f ∘ E.toBase 1) ((D x).comp (E.toBase 1)) x :=
    (hD.hasFDerivWithinAt x hx).hasFDerivAt (hO.mem_nhds hx)
  have hb : ∀ b : E 1, D x (E.toBase 1 b) ∈ A := fun b =>
    nn34_hasFDerivAt_mem hA.isClosed h1
      (Filter.mem_of_superset (hO.mem_nhds hx) fun y hy => hfA _ hy) b
  have hcl : IsClosed {h : E 0 | D x h ∈ A} := hA.isClosed.preimage (D x).continuous
  have hd : DenseRange (E.toBase 1) := by
    have := E.denseRange_inclK 0 1
    have e : (E.inclK 0 1 : E (0 + 1) → E 0) = E.toBase 1 := funext fun y => by
      rw [← E.toBase_inclK 0 1 y]; rfl
    rwa [e] at this
  have : closure (range (E.toBase 1)) ⊆ {h : E 0 | D x h ∈ A} :=
    closure_minimal (by rintro _ ⟨b, rfl⟩; exact hb b) hcl
  exact this (hd.closure_range ▸ mem_univ h)

/-- **The sc-subspace `A¹ ⊕ A` of `TF = F¹ ⊕ F`.** -/
def tanSub (A : Submodule ℝ (F 0)) : Submodule ℝ (F.tangent 0) :=
  (F.levelSub A 1).prod A

lemma mem_levelSub_tanSub {m : ℕ} {p : F.tangent m} :
    p ∈ F.tangent.levelSub (tanSub A) m ↔ p.1 ∈ F.levelSub A (m + 1) ∧ p.2 ∈ F.levelSub A m := by
  rw [ScBanach.mem_levelSub, ScBanach.tangent_toBase]
  change F.toBase 1 (F.shift.toBase m p.1) ∈ A ∧ F.toBase m p.2 ∈ A ↔ _
  rw [ScBanach.mem_levelSub, ScBanach.mem_levelSub, ← F.shift_toBase m p.1]

include hA in
lemma isScSubspace_tanSub : F.tangent.IsScSubspace (tanSub A) := by
  refine ⟨?_, fun m => ?_⟩
  · change IsClosed (((F.levelSub A 1 : Set (F 1)) ×ˢ (A : Set (F 0))))
    exact (F.isClosed_levelSub hA.isClosed 1).prod hA.isClosed
  · rintro p hp
    rw [SetLike.mem_coe, mem_levelSub_tanSub] at hp
    have h1 := hA.2 (m + 1) hp.1
    have h2 := hA.2 m hp.2
    have hS : (F.levelSub A (m + 1) ∩ F.smoothLvl (m + 1) : Set (F (m + 1))) ×ˢ
        (F.levelSub A m ∩ F.smoothLvl m : Set (F m)) ⊆
        (F.tangent.levelSub (tanSub A) m : Set (F.tangent m)) ∩ F.tangent.smoothLvl m := by
      rintro q ⟨⟨hq1, hq1'⟩, hq2, hq2'⟩
      refine ⟨(mem_levelSub_tanSub (m := m)).2 ⟨hq1, hq2⟩, ?_⟩
      rw [ScBanach.prod_smoothLvl, ScBanach.shift_smoothLvl]
      exact ⟨hq1', hq2'⟩
    refine closure_mono hS ?_
    rw [closure_prod_eq]
    exact ⟨h1, h2⟩

/-- **The sc-operator `(TF).ofSubspace (A¹ ⊕ A) → T(F.ofSubspace A)`**, `(a, b) ↦ (a, b)`. -/
def tanSubOp : ScOperator (F.tangent.ofSubspace (isScSubspace_tanSub hA)) (F.ofSubspace hA).tangent
    where
  lvl m :=
    ContinuousLinearMap.prod
      ((((ContinuousLinearMap.fst ℝ (F (m + 1)) (F m)).comp
          (F.tangent.levelSub (tanSub A) m).subtypeL).codRestrict (F.levelSub A (m + 1))
        fun p => ((mem_levelSub_tanSub (m := m)).1 p.2).1))
      ((((ContinuousLinearMap.snd ℝ (F (m + 1)) (F m)).comp
          (F.tangent.levelSub (tanSub A) m).subtypeL).codRestrict (F.levelSub A m)
        fun p => ((mem_levelSub_tanSub (m := m)).1 p.2).2))
  incl_comm _ _ := rfl

lemma tanSubOp_apply (m : ℕ) (p : (F.tangent.ofSubspace (isScSubspace_tanSub hA)) m) :
    ((tanSubOp hA m p).1.1, (tanSubOp hA m p).2.1) = p.1 := rfl

/-- **Restriction of the target, sc^k.** -/
theorem isSck_scCod : ∀ (k : ℕ) {E F : ScBanach} {A : Submodule ℝ (F 0)} (hA : F.IsScSubspace A)
    {U : Set (E 0)}, IsOpen U → ∀ {f : E 0 → F 0} {g : E 0 → (F.ofSubspace hA) 0},
    IsSck k E F U f → (∀ x ∈ U, (g x).1 = f x) → IsSck k E (F.ofSubspace hA) U g
  | 0, _, _, _, hA, _, _, _, _, hf, hg => isSc0_scCod hA hf hg
  | k + 1, E, F, A, hA, U, hU, f, g, hf, hg => by
    have hDom : IsScDomain E U :=
      (show IsRelOpenInQuadrant E univ U from
        ⟨isPartialQuadrant_univ E, U, hU, (inter_univ _).symm⟩).isScDomain
    have hTU : IsOpen (E.tangentSet U) := by
      change IsOpen ((fun p : E.tangent 0 => p.1) ⁻¹' E.lvlSet U 1)
      exact (E.isOpen_lvlSet hU 1).preimage continuous_fst
    set D := scDeriv U f
    have hD : IsSc1With U f D := hf.1.isSc1With_scDeriv
    have hfA : ∀ x ∈ U, f x ∈ A := fun x hx => hg x hx ▸ (g x).2
    have hDA : ∀ x ∈ E.lvlSet U 1, ∀ h, D x h ∈ A := fun x hx h =>
      nn34_deriv_mem hA hU hD hfA hx h
    classical
    let D0 : E 1 → E 0 →L[ℝ] F 0 := fun x => if ∀ h, D x h ∈ A then D x else 0
    have hD0 : ∀ x h, D0 x h ∈ F.levelSub A 0 := by
      intro x h
      rw [ScBanach.levelSub_zero]
      simp only [D0]
      split_ifs with hx
      · exact hx h
      · exact A.zero_mem
    let D' : E 1 → E 0 →L[ℝ] (F.ofSubspace hA) 0 := fun x =>
      (D0 x).codRestrict (F.levelSub A 0) (hD0 x)
    have hD'v : ∀ x ∈ E.lvlSet U 1, ∀ h, (D' x h).1 = D x h := by
      intro x hx h
      change D0 x h = D x h
      simp only [D0]
      rw [if_pos (hDA x hx)]
    -- the tangent map of `f` takes values in `A¹ ⊕ A`
    have hTf : ∀ p ∈ E.tangentSet U, tangentMap U f p ∈ tanSub A := by
      intro p hp
      obtain ⟨hy, -⟩ := nn34_levelMap hA hD.isSc0 hg hp
      exact ⟨hy, hDA p.1 hp p.2⟩
    have hB := isScSubspace_tanSub hA
    -- the tangent map of `g` is `Tf` read in `A¹ ⊕ A`, followed by `tanSubOp`
    have hEq : ∀ p ∈ E.tangentSet U,
        tangentMapWith g D' p = tanSubOp hA 0 (scCod hB (tangentMap U f) p) := by
      intro p hp
      obtain ⟨hy, e⟩ := nn34_levelMap hA hD.isSc0 hg hp
      have hv := scCod_val hB (hTf p hp)
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change (levelMap g 1 p.1).1 = (scCod hB (tangentMap U f) p).1.1
        rw [e, hv]; rfl
      · change (D' p.1 p.2).1 = (scCod hB (tangentMap U f) p).1.2
        rw [hD'v _ hp, hv]; rfl
    have hT0 : IsSc0 E.tangent (F.ofSubspace hA).tangent (E.tangentSet U)
        (tangentMapWith g D') := by
      have h0 := isSc0_scCod hB hf.2.isSc0 (fun p hp => scCod_val hB (hTf p hp))
      exact ((tanSubOp hA).isSc0.comp h0 (mapsTo_univ _ _)).congr fun p hp => (hEq p hp).symm
    have hg1 : IsSc1With U g D' :=
      { isSc0 := isSc0_scCod hA hD.isSc0 hg
        hasFDerivWithinAt := fun x hx => by
          refine nn34_hasFDerivWithinAt_subtype ?_
          have e1 : (F.levelSub A 0).subtypeL.comp ((D' x).comp (E.toBase 1)) =
              (D x).comp (E.toBase 1) := by
            ext h; exact hD'v x hx _
          rw [e1]
          exact (hD.hasFDerivWithinAt x hx).congr (fun y hy => hg _ hy) (hg _ hx)
        tangent_isSc0 := hT0 }
    refine ⟨hg1.isSc1, ?_⟩
    have hIH := isSck_scCod k hB hTU hf.2 (fun p hp => scCod_val hB (hTf p hp))
    have hc := IsSck.comp hDom.tangentSet (isScDomain_univ _)
      ((tanSubOp hA).isScSmooth (isScDomain_univ _) k) hIH (mapsTo_univ _ _)
    refine IsSck.congr hDom.tangentSet (fun p hp => ?_) hc
    rw [IsSc1.tangentMap_eqOn hg1 hDom.uniqueDiffWithinAt_one hp]
    exact (hEq p hp).symm

/-- **Restriction of the target, sc-smooth**: an sc-smooth map on an open set with values in the
sc-subspace `A`, read in `A`, is sc-smooth. -/
theorem isScSmooth_scCod {U : Set (E 0)} (hU : IsOpen U) {f : E 0 → F 0}
    (hf : IsScSmooth U f) (hfA : ∀ x ∈ U, f x ∈ A) : IsScSmooth U (scCod hA f) :=
  fun k => isSck_scCod k hA hU (hf k) fun x hx => scCod_val hA (hfA x hx)

/-- The whole space is an sc-subspace of itself. -/
lemma isScSubspace_top (F : ScBanach) : F.IsScSubspace ⊤ := by
  refine ⟨by rw [Submodule.top_coe]; exact isClosed_univ, fun m => ?_⟩
  have e : (F.levelSub ⊤ m : Set (F m)) = univ := by
    ext x; simp [ScBanach.mem_levelSub]
  rw [e, univ_inter, (F.dense_smooth m).closure_eq]

/-- **Witness** for the hypotheses of `isScSmooth_scCod`: the identity of `F` on `F` with
values in the sc-subspace `⊤`. -/
lemma isScSmooth_scCod_witness (F : ScBanach) :
    F.IsScSubspace ⊤ ∧ IsOpen (univ : Set (F 0)) ∧ IsScSmooth (E := F) (F := F) univ id ∧
      ∀ x ∈ (univ : Set (F 0)), id x ∈ (⊤ : Submodule ℝ (F 0)) :=
  ⟨isScSubspace_top F, isOpen_univ,
    (ScOperator.id F).isScSmooth (isScDomain_univ F), fun _ _ => Submodule.mem_top⟩

end CodSub

end GWMemoir
