import GWMemoir.FilledSection

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 under sc-isomorphisms of the base and the fibre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), in the local coordinates of `GWMemoir.FilledSection`.

For sc-isomorphisms `S : E ≅ E'`, `T : F ≅ F'` and `f : U → F` on an open `U ⊆ E₀`, the conjugate
`g = T ∘ f ∘ S⁻¹` (`Polyfold.scIsoConjMap`) is defined on `U' = (S⁻¹)⁻¹(U)`.  The splitting
`E = A ⊕ H` of the coordinates `(a, v)`, `η` goes to `E' = S(A) ⊕ S(H)` (`cSub S A`, the preimage
of `A` under `S⁻¹`).

## Main results

* `prop_4_7_conj`, `prop_4_25_conj`, `prop_4_23_conj`, `prop_4_8_conj`: each of the four
  propositions for `f` on `U` gives the same proposition for `g` on `U'`;
* `derivOpAt_conj_fredholm`: at every smooth point of `U'` the linearization of `g` is sc-Fredholm
  of the same index as that of `f` at the corresponding point, and regularizing when that one is.

The constants change: the radius of Proposition 4.25 and the bound of the compactness property are
multiplied by norms of `S`, `S⁻¹` and `T` on the levels involved.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace GWMemoir

open Polyfold

/-- An open subset of level `0` is an sc-domain. -/
lemma atlasSec_isScDomain {E : ScBanach} {U : Set (E 0)} (hU : IsOpen U) : IsScDomain E U :=
  (show IsRelOpenInQuadrant E univ U from
    ⟨isPartialQuadrant_univ E, U, hU, (inter_univ U).symm⟩).isScDomain

/-- An open subset of level `0` is relatively open in the quadrant `E₀`. -/
lemma atlasSec_relOpen {E : ScBanach} {U : Set (E 0)} (hU : IsOpen U) :
    IsRelOpenInQuadrant E univ U :=
  ⟨isPartialQuadrant_univ E, U, hU, (inter_univ U).symm⟩

section Conj

variable {E F E' F' : ScBanach} (S : ScIso E E') (T : ScIso F F')

/-- The image `S(A)` of a subspace of `E₀`, as the preimage of `A` under `S⁻¹`. -/
def cSub (A : Submodule ℝ (E 0)) : Submodule ℝ (E' 0) :=
  A.comap ((S 0).symm.toLinearEquiv : E' 0 →ₗ[ℝ] E 0)

lemma mem_cSub {A : Submodule ℝ (E 0)} {x : E' 0} : x ∈ cSub S A ↔ (S 0).symm x ∈ A := Iff.rfl

@[simp] lemma cSub_bot : cSub S (⊥ : Submodule ℝ (E 0)) = ⊥ := by
  ext x
  rw [mem_cSub, Submodule.mem_bot, Submodule.mem_bot]
  exact ⟨fun h => by simpa using congrArg (S 0) h, fun h => by rw [h, map_zero]⟩

@[simp] lemma cSub_top : cSub S (⊤ : Submodule ℝ (E 0)) = ⊤ := by
  ext x; simp [mem_cSub]

variable {S}

lemma mem_lvlSet_conj {U : Set (E 0)} {m : ℕ} {x : E' m} :
    x ∈ E'.lvlSet ((S 0).symm ⁻¹' U) m ↔ (S m).symm x ∈ E.lvlSet U m := by
  rw [ScBanach.mem_lvlSet, ScBanach.mem_lvlSet, ScIso.symm_toBase_comm]; rfl

lemma mem_levelSub_conj {A : Submodule ℝ (E 0)} {m : ℕ} {x : E' m} :
    x ∈ E'.levelSub (cSub S A) m ↔ (S m).symm x ∈ E.levelSub A m := by
  rw [ScBanach.mem_levelSub, ScBanach.mem_levelSub, ScIso.symm_toBase_comm]; rfl

lemma symm_mem_smoothLvl {m : ℕ} {x : E' m} (hx : x ∈ E'.smoothLvl m) :
    (S m).symm x ∈ E.smoothLvl m := by
  change E.toBase m _ ∈ E.smooth
  rw [ScIso.symm_toBase_comm]
  exact ScOperator.map_smooth S.symm.toScOperator hx

variable (S)

/-- The level maps of the conjugate: `g_m = T_m ∘ f_m ∘ S_m⁻¹` on `U'_m`. -/
lemma levelMap_conj {U : Set (E 0)} {f : E 0 → F 0} (hf : IsSc0 E F U f) {m : ℕ} {x : E' m}
    (hx : x ∈ E'.lvlSet ((S 0).symm ⁻¹' U) m) :
    levelMap (scIsoConjMap S T f) m x = T m (levelMap f m ((S m).symm x)) := by
  apply levelMap_eq_of_toBase_eq
  rw [T.toBase_comm, hf.toBase_levelMap (mem_lvlSet_conj.1 hx), ScIso.symm_toBase_comm]
  rfl

variable {U : Set (E 0)} {f : E 0 → F 0} {A H : Submodule ℝ (E 0)}

/-! ## Proposition 4.7 -/

/-- **Proposition 4.7 for the conjugate**: sc-smooth and regularizing. -/
theorem prop_4_7_conj (hU : IsOpen U) (h : Prop_4_7 U f) :
    Prop_4_7 ((S 0).symm ⁻¹' U) (scIsoConjMap S T f) := by
  refine ⟨isScSmooth_conjMap S T (atlasSec_isScDomain hU)
    (atlasSec_isScDomain (hU.preimage (S 0).symm.continuous)) h.1, fun m x hx hr => ?_⟩
  obtain ⟨w, hw⟩ := hr
  have h1 : f (E.toBase m ((S m).symm x)) ∈ range (F.toBase (m + 1)) := by
    refine ⟨(T (m + 1)).symm w, ?_⟩
    rw [ScIso.symm_toBase_comm, hw, ScIso.symm_toBase_comm]
    exact (T 0).symm_apply_apply _
  obtain ⟨v, hv⟩ := h.2 m _ (mem_lvlSet_conj.1 hx) h1
  refine ⟨S (m + 1) v, ?_⟩
  rw [S.toBase_comm, hv, ScIso.symm_toBase_comm, ContinuousLinearEquiv.apply_symm_apply]

/-! ## Proposition 4.25 -/

/-- **Proposition 4.25 for the conjugate**, for the splitting `S(A) ⊕ S(H)`. -/
theorem prop_4_25_conj (hU : IsOpen U) (hf : IsScSmooth U f) (h : Prop_4_25 U f A H) :
    Prop_4_25 ((S 0).symm ⁻¹' U) (scIsoConjMap S T f) (cSub S A) (cSub S H) := by
  intro m lam hlam
  set c0 := ‖((S 0).symm : E' 0 →L[ℝ] E 0)‖
  set cm := ‖((S m).symm : E' m →L[ℝ] E m)‖
  set tm := ‖(T m : F m →L[ℝ] F' m)‖
  have hc0 : 0 ≤ c0 := norm_nonneg _
  have hcm : 0 ≤ cm := norm_nonneg _
  have htm : 0 ≤ tm := norm_nonneg _
  have hpos : 0 < (tm + 1) * (cm + 1) := by positivity
  obtain ⟨r, hr, hH⟩ := h m (lam / ((tm + 1) * (cm + 1))) (div_pos hlam hpos)
  have hU' := atlasSec_isScDomain (E := E') (hU.preimage (S 0).symm.continuous)
  refine ⟨r / (max c0 cm + 1), div_pos hr (by positivity), ?_⟩
  intro a ha har haU η hη hηr haηU k hk
  have hle : ∀ c, 0 ≤ c → c ≤ max c0 cm → ∀ t : ℝ, 0 ≤ t → t < r / (max c0 cm + 1) →
      c * t < r := by
    intro c hc hcle t ht htr
    have h1 : c * t ≤ max c0 cm * t := mul_le_mul_of_nonneg_right hcle ht
    have h2 : max c0 cm * t < (max c0 cm + 1) * (r / (max c0 cm + 1)) := by
      have hM : 0 ≤ max c0 cm := le_max_of_le_left hc0
      nlinarith
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    linarith
  have ha1 : E.toBase (m + 1) ((S (m + 1)).symm a) ∈ A := by
    rw [ScIso.symm_toBase_comm]; exact ha
  have har1 : ‖E.toBase (m + 1) ((S (m + 1)).symm a)‖ < r := by
    rw [ScIso.symm_toBase_comm]
    exact lt_of_le_of_lt (((S 0).symm : E' 0 →L[ℝ] E 0).le_opNorm _)
      (hle c0 hc0 (le_max_left _ _) _ (norm_nonneg _) har)
  have hη1 : (S (m + 1)).symm η ∈ E.levelSub H (m + 1) := mem_levelSub_conj.1 hη
  have hηr1 : ‖E.incl m ((S (m + 1)).symm η)‖ < r := by
    have e : E.incl m ((S (m + 1)).symm η) = (S m).symm (E'.incl m η) := S.symm.incl_comm m η
    rw [e]
    exact lt_of_le_of_lt (((S m).symm : E' m →L[ℝ] E m).le_opNorm _)
      (hle cm hcm (le_max_right _ _) _ (norm_nonneg _) hηr)
  have hk1 : (S m).symm k ∈ E.levelSub H m := mem_levelSub_conj.1 hk
  have hb := hH _ ha1 har1 (mem_lvlSet_conj.1 haU) _ hη1 hηr1
    (by rw [← map_add]; exact mem_lvlSet_conj.1 haηU) _ hk1
  rw [levelDeriv_conjMap S T (atlasSec_isScDomain hU) hU' hf m haU,
    levelDeriv_conjMap S T (atlasSec_isScDomain hU) hU' hf m haηU, map_add, ← map_sub]
  calc ‖T m (levelDeriv (scDeriv U f) m ((S (m + 1)).symm a) ((S m).symm k) -
          levelDeriv (scDeriv U f) m ((S (m + 1)).symm a + (S (m + 1)).symm η) ((S m).symm k))‖
      ≤ tm * ‖levelDeriv (scDeriv U f) m ((S (m + 1)).symm a) ((S m).symm k) -
          levelDeriv (scDeriv U f) m ((S (m + 1)).symm a + (S (m + 1)).symm η)
            ((S m).symm k)‖ := (T m : F m →L[ℝ] F' m).le_opNorm _
    _ ≤ tm * (lam / ((tm + 1) * (cm + 1)) * ‖(S m).symm k‖) :=
        mul_le_mul_of_nonneg_left hb htm
    _ ≤ tm * (lam / ((tm + 1) * (cm + 1)) * (cm * ‖k‖)) := by
        gcongr
        exact ((S m).symm : E' m →L[ℝ] E m).le_opNorm _
    _ ≤ lam * ‖k‖ := by
        have hk0 : 0 ≤ ‖k‖ := norm_nonneg _
        rw [show tm * (lam / ((tm + 1) * (cm + 1)) * (cm * ‖k‖)) =
          (tm / (tm + 1)) * (cm / (cm + 1)) * (lam * ‖k‖) by field_simp]
        have h1 : tm / (tm + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have h2 : cm / (cm + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have h3 : 0 ≤ lam * ‖k‖ := by positivity
        have h4 : 0 ≤ tm / (tm + 1) := by positivity
        have h5 : 0 ≤ cm / (cm + 1) := by positivity
        calc (tm / (tm + 1)) * (cm / (cm + 1)) * (lam * ‖k‖) ≤ 1 * 1 * (lam * ‖k‖) := by
              gcongr
          _ = lam * ‖k‖ := by ring

/-! ## The linearizations -/

/-- The base map of the linearization of the conjugate is `T ∘ Df(S⁻¹x) ∘ S⁻¹`. -/
lemma derivOpAt_conj_apply (hU : IsOpen U) (hf : IsScSmooth U f)
    (hg : IsScSmooth ((S 0).symm ⁻¹' U) (scIsoConjMap S T f)) {x : E' 1}
    (hx : x ∈ E'.lvlSet ((S 0).symm ⁻¹' U) 1) (hs : x ∈ E'.smoothLvl 1) (v : E' 0) :
    derivOpAt hg hx hs 0 v =
      T 0 (derivOpAt hf (mem_lvlSet_conj.1 hx) (symm_mem_smoothLvl hs) 0 ((S 0).symm v)) := by
  rw [derivOpAt_zero, derivOpAt_zero]
  exact scDeriv_conjMap S T (atlasSec_isScDomain hU)
    (atlasSec_isScDomain (hU.preimage (S 0).symm.continuous)) hf hx v

/-- **The linearizations of the conjugate**: at a smooth point `x` of `U'`, `Dg(x)` is
sc-Fredholm of the index of `Df(S⁻¹x)` when `Df(S⁻¹x)` is sc-Fredholm, and regularizing when
`Df(S⁻¹x)` is. -/
theorem derivOpAt_conj_fredholm (hU : IsOpen U) (hf : IsScSmooth U f)
    (hg : IsScSmooth ((S 0).symm ⁻¹' U) (scIsoConjMap S T f)) {x : E' 1}
    (hx : x ∈ E'.lvlSet ((S 0).symm ⁻¹' U) 1) (hs : x ∈ E'.smoothLvl 1) :
    (IsScFredholm (derivOpAt hf (mem_lvlSet_conj.1 hx) (symm_mem_smoothLvl hs)) →
      IsScFredholm (derivOpAt hg hx hs) ∧
        scIndex (derivOpAt hg hx hs) =
          scIndex (derivOpAt hf (mem_lvlSet_conj.1 hx) (symm_mem_smoothLvl hs))) ∧
    ((derivOpAt hf (mem_lvlSet_conj.1 hx) (symm_mem_smoothLvl hs)).IsRegularizing →
      (derivOpAt hg hx hs).IsRegularizing) := by
  have hL := derivOpAt_conj_apply S T hU hf hg hx hs
  refine ⟨fun hF => isScFredholm_of_conj S T hL hF, fun hR m e he => ?_⟩
  obtain ⟨w, hw⟩ := he
  have h1 : derivOpAt hf (mem_lvlSet_conj.1 hx) (symm_mem_smoothLvl hs) 0 ((S 0).symm e) ∈
      range (F.toBase m) := by
    refine ⟨(T m).symm w, ?_⟩
    rw [ScIso.symm_toBase_comm, hw, hL]
    exact (T 0).symm_apply_apply _
  obtain ⟨u, hu⟩ := hR m _ h1
  exact ⟨S m u, by rw [S.toBase_comm, hu, ContinuousLinearEquiv.apply_symm_apply]⟩

/-! ## Proposition 4.23 -/

/-- **Proposition 4.23 for the conjugate**, for the splitting `S(A) ⊕ S(H)`. -/
theorem prop_4_23_conj (hU : IsOpen U) (hf : IsScSmooth U f)
    (hg : IsScSmooth ((S 0).symm ⁻¹' U) (scIsoConjMap S T f)) (h : Prop_4_23 U f A H hf) :
    Prop_4_23 ((S 0).symm ⁻¹' U) (scIsoConjMap S T f) (cSub S A) (cSub S H) hg := by
  have hU' := atlasSec_isScDomain (E := E') (hU.preimage (S 0).symm.continuous)
  obtain ⟨⟨hF, hI⟩, h2, h3⟩ := h
  refine ⟨⟨fun x hx hs => ?_, fun x hx hs x' hx' hs' => ?_⟩, fun m => ?_, ?_⟩
  · exact ((derivOpAt_conj_fredholm S T hU hf hg hx hs).1 (hF _ _ _)).1
  · rw [((derivOpAt_conj_fredholm S T hU hf hg hx hs).1 (hF _ _ _)).2,
      ((derivOpAt_conj_fredholm S T hU hf hg hx' hs').1 (hF _ _ _)).2]
    exact hI _ _ _ _ _ _
  · -- bullet (2)
    obtain ⟨r, hr, hC⟩ := h2 m
    set c0 := ‖((S 0).symm : E' 0 →L[ℝ] E 0)‖
    refine ⟨r / (c0 + 1), div_pos hr (by positivity), fun a ha har => ?_⟩
    have ha1 : E.toBase m ((S m).symm a) ∈ A := by rw [ScIso.symm_toBase_comm]; exact ha
    have har1 : ‖E.toBase m ((S m).symm a)‖ < r := by
      rw [ScIso.symm_toBase_comm]
      refine lt_of_le_of_lt (((S 0).symm : E' 0 →L[ℝ] E 0).le_opNorm _) ?_
      have hc0 : 0 ≤ c0 := norm_nonneg _
      have h1 : c0 * ‖E'.toBase m a‖ ≤ c0 * (r / (c0 + 1)) :=
        mul_le_mul_of_nonneg_left har.le hc0
      have h2 : c0 * (r / (c0 + 1)) < r := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    let Λ : E'.levelSub (cSub S H) m →L[ℝ] E.levelSub H m :=
      (((S m).symm : E' m →L[ℝ] E m).comp (E'.levelSub (cSub S H) m).subtypeL).codRestrict
        (E.levelSub H m) fun η => mem_levelSub_conj.1 η.2
    have hmaps : MapsTo Λ {η | a + (η : E' m) ∈ E'.lvlSet ((S 0).symm ⁻¹' U) m}
        {η | (S m).symm a + (η : E m) ∈ E.lvlSet U m} := by
      intro η hη
      have := mem_lvlSet_conj.1 hη
      rw [map_add] at this
      exact this
    refine (((T m : F m →L[ℝ] F' m).contDiff.comp_contDiffOn
      ((hC _ ha1 har1).comp Λ.contDiff.contDiffOn hmaps))).congr fun η hη => ?_
    rw [levelMap_conj S T hf.isSc1.isSc0 hη, map_add]
    rfl
  · -- bullet (3)
    intro K hK hKH hKs m p p₀ k y z hp hp₀ hpc hk hkb hD hy hz
    let L : E' 0 →ₗ[ℝ] E 0 := ((S 0).symm.toLinearEquiv : E' 0 →ₗ[ℝ] E 0)
    have := hK
    have hK1 : FiniteDimensional ℝ (K.map L) := inferInstance
    have hKH1 : K.map L ≤ H := by rintro _ ⟨w, hw, rfl⟩; exact hKH hw
    have hKs1 : K.map L ≤ E.smooth := by
      rintro _ ⟨w, hw, rfl⟩; exact ScOperator.map_smooth S.symm.toScOperator (hKs hw)
    have hsup : (cSub S A ⊔ K).map L ≤ A ⊔ K.map L := by
      rw [Submodule.map_sup]
      exact sup_le_sup_right (Submodule.map_le_iff_le_comap.2 le_rfl) _
    obtain ⟨Mk, hMk⟩ := hkb
    obtain ⟨Mz, hMz⟩ := hz
    have hD1 : ∀ j, levelDeriv (scDeriv U f) m ((S (m + 1)).symm (p j)) ((S m).symm (k j)) =
        (T m).symm (y j) + F.incl m ((T (m + 1)).symm (z j)) := by
      intro j
      have e := hD j
      rw [levelDeriv_conjMap S T (atlasSec_isScDomain hU) hU' hf m (hp j).2] at e
      have ez : F.incl m ((T (m + 1)).symm (z j)) = (T m).symm (F'.incl m (z j)) :=
        T.symm.incl_comm m (z j)
      rw [ez]
      change _ = (T m).symm (y j) + (T m).symm (F'.incl m (z j))
      rw [← map_add, ← e, ContinuousLinearEquiv.symm_apply_apply]
    obtain ⟨h₀, φ, hφ, hlim⟩ := h3 (K.map L) hK1 hKH1 hKs1 m (fun j => (S (m + 1)).symm (p j))
      ((S m).symm p₀) (fun j => (S m).symm (k j)) (fun j => (T m).symm (y j))
      (fun j => (T (m + 1)).symm (z j))
      (fun j => ⟨by rw [ScIso.symm_toBase_comm]; exact hsup ⟨_, (hp j).1, rfl⟩,
        mem_lvlSet_conj.1 (hp j).2⟩)
      (by rw [ScIso.symm_toBase_comm]; exact hp₀)
      (by
        have e : (fun j => E.incl m ((S (m + 1)).symm (p j))) =
            fun j => (S m).symm (E'.incl m (p j)) := funext fun j => S.symm.incl_comm m (p j)
        rw [e]
        exact ((S m).symm.continuous.tendsto _).comp hpc)
      (fun j => mem_levelSub_conj.1 (hk j))
      ⟨‖((S m).symm : E' m →L[ℝ] E m)‖ * Mk, fun j =>
        (((S m).symm : E' m →L[ℝ] E m).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hMk j) (norm_nonneg _))⟩
      hD1
      (by
        have h := ((T m).symm.continuous.tendsto 0).comp hy
        rw [map_zero] at h
        exact h)
      ⟨‖((T (m + 1)).symm : F' (m + 1) →L[ℝ] F (m + 1))‖ * Mz, fun j =>
        (((T (m + 1)).symm : F' (m + 1) →L[ℝ] F (m + 1)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hMz j) (norm_nonneg _))⟩
    refine ⟨S m h₀, φ, hφ, ?_⟩
    have e : k ∘ φ = (S m) ∘ ((fun j => (S m).symm (k j)) ∘ φ) :=
      funext fun j => ((S m).apply_symm_apply _).symm
    rw [e]
    exact ((S m).continuous.tendsto _).comp hlim

/-! ## Proposition 4.8 -/

/-- **Proposition 4.8 for the conjugate**: sc-smooth, and `g − g(0)` conjugated near `0` to a
basic germ. -/
theorem prop_4_8_conj (hU : IsOpen U) (h : Prop_4_8 U f) :
    Prop_4_8 ((S 0).symm ⁻¹' U) (scIsoConjMap S T f) := by
  obtain ⟨hf, V, hV, h0, hc⟩ := h
  have hUo' : IsOpen ((S 0).symm ⁻¹' U) := hU.preimage (S 0).symm.continuous
  refine ⟨isScSmooth_conjMap S T (atlasSec_isScDomain hU) (atlasSec_isScDomain hUo') hf,
    (S 0).symm ⁻¹' V, hV.preimage (S 0).symm.continuous, by simpa using h0, ?_⟩
  have himg : S.symm 0 '' ((S 0).symm ⁻¹' U ∩ (S 0).symm ⁻¹' V) = U ∩ V := by
    rw [← preimage_inter]
    exact (S 0).symm.surjective.image_preimage _
  refine IsConjugateToBasicGerm.of_scIso (atlasSec_relOpen (hUo'.inter
    (hV.preimage (S 0).symm.continuous))) S.symm T.symm
    (by rw [himg]; exact atlasSec_relOpen (hU.inter hV)) ?_
  have e : (fun u' => T.symm 0 (scIsoConjMap S T f ((S.symm 0).symm u') -
      scIsoConjMap S T f 0)) = fun u => f u - f 0 := by
    funext u
    change (T 0).symm (T 0 (f ((S 0).symm ((S 0).symm.symm u))) - T 0 (f ((S 0).symm 0))) = _
    rw [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply, map_zero,
      ← map_sub, ContinuousLinearEquiv.symm_apply_apply]
  rw [himg, e]
  exact hc

end Conj

end GWMemoir
