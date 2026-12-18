import GWMemoir.P1BunN4Fill
import GWMemoir.NcMapShift

/-!
# Propositions 4.7, 4.23, 4.25 for `f′` in the chart re-centred at a smooth point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118), 4.25 (p. 121), with the proof of Proposition 4.8 (p. 121), for the filled section
`f′ = ntFillG C hcap e` over a tree chart, in the coordinates `v ↦ v + y` at a smooth point `y`.

## The translate of a section `f(p, x) = S_p x + N(x) + c(p)`

For sc-Banach spaces `E`, `F`, open `U ⊆ U₀ ⊆ V ⊕ E`, a section `f` on `U₀` and a smooth point
`y = (y₁, y₂) ∈ U`, the translate `g(v) = f(v + y)` on `U − y`:

* `p1b4_scDeriv_transl`, `p1b4_levelDeriv_transl`, `p1b4_derivOpAt_transl`: the derivatives of
  `g` on every level are those of `f` (on `U₀`) at the translated points;
* `p1b4_prop_4_7_transl`: Proposition 4.7 passes from `f` on `U` to `g`;
* `p1b4_prop_4_23_13_transl`: bullets (1) and (3) of Proposition 4.23 with `A = V ⊕ 0`,
  `H = 0 ⊕ E` pass from `f` on `U₀` to `g` (for (3) along `K`, the translated points lie in
  `A ⊕ (K + ℝ(0, y₂))`);
* if `f = ppMap S N c` with `N` level-wise `C^∞` and `c` with smooth values, then
  `g = ppMap S' N' c'` with `S'_p = S_{p + y₁}`, `N'(x) = N(x + y₂)`,
  `c'(p) = S_{p + y₁} y₂ + c(p + y₁)` (`p1b4_transl_eq`), of the same kind, so bullet (2) of
  Proposition 4.23 and Proposition 4.25 hold for `g` (`GWMemoir.pp_prop_4_23_2`,
  `GWMemoir.pp_prop_4_25`);
* **`p1b4_coord_pp`**: from `P1NCProps` for `f` on `U₀` (Propositions 4.7, 4.23, 4.25 with
  `A = V ⊕ 0`, `H = 0 ⊕ E`, sc-Fredholm of index `n` at smooth points), the conclusion of the
  field `coord` of `P1B3Inputs` at `y`, with `A = V ⊕ 0`, `H = 0 ⊕ E`,
  `B' = V ⊕ K'`, `X' = 0 ⊕ X''` (`K'` the second projection of the kernel of the
  linearization of `g` at `0`, `X''` an sc-complement of `K'`, as in
  `GWMemoir.PFCore.props`).

## The filled section

* **`p1b4_coord`**: for smooth `eⱼ` and the conclusions `NTFinMainOf` of step 7 for `f′`,
  `P1B3Coord` holds at every smooth point of `O`; `f′ = ppMap (ntS C) (ntDiscN C hcap) (c − g)`
  (`GWMemoir.ntFillG_eq`), `LacLvl (ntDiscN C hcap)` (`GWMemoir.ntPtd_lacLvl_N`), and the
  constants have smooth values (`GWMemoir.ntc_smooth`, `GWMemoir.ntEAnti_smooth`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Derivatives of a translate -/

section Transl

variable {G H : ScBanach}

open scoped Classical in
/-- The level derivative depends only on the derivative at the shifted point. -/
lemma p1b4_levelDeriv_congr {D D' : G 1 → G 0 →L[ℝ] H 0} {m : ℕ} {x x' : G (m + 1)}
    (h : D (G.shift.toBase m x) = D' (G.shift.toBase m x')) :
    levelDeriv D m x = levelDeriv D' m x' := by
  have key : ∀ (D₁ : G 1 → G 0 →L[ℝ] H 0) (z : G (m + 1)), levelDeriv D₁ m z =
      (fun T : G 0 →L[ℝ] H 0 => if h : ∃ T' : G m →L[ℝ] H m,
        ∀ v, H.toBase m (T' v) = T (G.toBase m v) then h.choose else 0)
        (D₁ (G.shift.toBase m z)) := fun _ _ => rfl
  rw [key D, key D', h]

variable {U₀ U : Set (G 0)} (hU₀ : IsOpen U₀) (hU : IsOpen U) (hsub : U ⊆ U₀)
  {f : G 0 → H 0} {e : G 0} (he : e ∈ G.smooth)

include hU in
lemma p1b4_isOpen_transl : IsOpen ((fun v => v + e) ⁻¹' U) :=
  hU.preimage (continuous_id.add continuous_const)

include hsub in
lemma p1b4_mem_transl {m : ℕ} {x : G m} (hx : x ∈ G.lvlSet ((fun v => v + e) ⁻¹' U) m) :
    x + ncMap_lift he m ∈ G.lvlSet U₀ m := by
  rw [ScBanach.mem_lvlSet, map_add, ncMap_toBase_lift]
  exact hsub ((ScBanach.mem_lvlSet ..).1 hx)

include hU₀ hU hsub in
/-- **The derivative of the translate**: `Dg(x) = Df(x + y)`. -/
theorem p1b4_scDeriv_transl (hf : IsSc1 U₀ f)
    (hg : IsSc1 ((fun v => v + e) ⁻¹' U) fun v => f (v + e)) {x : G 1}
    (hx : x ∈ G.lvlSet ((fun v => v + e) ⁻¹' U) 1) :
    scDeriv ((fun v => v + e) ⁻¹' U) (fun v => f (v + e)) x =
      scDeriv U₀ f (x + ncMap_lift he 1) := by
  refine p1ncd_scDeriv_eq (p1b4_isOpen_transl hU) hg hx ?_
  have h1 := (p1ncd_hasFDerivAt hU₀ hf (p1b4_mem_transl hsub he hx)).comp x
    ((hasFDerivAt_id x).add_const (ncMap_lift he 1))
  have e1 : (f ∘ G.toBase 1) ∘ (fun z => id z + ncMap_lift he 1) =
      (fun v => f (v + e)) ∘ G.toBase 1 := by
    funext z
    simp only [Function.comp_apply, id, map_add, ncMap_toBase_lift]
  rw [e1, ContinuousLinearMap.comp_id] at h1
  exact h1

include hU₀ hU hsub in
/-- **The level derivatives of the translate**: `Dg_m(x) = Df_m(x + y)`. -/
theorem p1b4_levelDeriv_transl (hf : IsSc1 U₀ f)
    (hg : IsSc1 ((fun v => v + e) ⁻¹' U) fun v => f (v + e)) {m : ℕ} {x : G (m + 1)}
    (hx : x ∈ G.lvlSet ((fun v => v + e) ⁻¹' U) (m + 1)) :
    levelDeriv (scDeriv ((fun v => v + e) ⁻¹' U) (fun v => f (v + e))) m x =
      levelDeriv (scDeriv U₀ f) m (x + ncMap_lift he (m + 1)) := by
  refine p1b4_levelDeriv_congr ?_
  have hy : G.shift.toBase m x ∈ G.lvlSet ((fun v => v + e) ⁻¹' U) 1 := by
    rw [ScBanach.mem_lvlSet, ← G.shift_toBase]; exact hx
  rw [p1b4_scDeriv_transl hU₀ hU hsub he hf hg hy, map_add]
  congr 2
  apply G.toBase_injective 1
  rw [← G.shift_toBase, ncMap_toBase_lift, ncMap_toBase_lift]

include hU₀ hU hsub in
/-- **The linearization of the translate at a smooth point** is that of `f` on `U₀` at the
translated point. -/
theorem p1b4_derivOpAt_transl (hf : IsScSmooth U₀ f)
    (hg : IsScSmooth ((fun v => v + e) ⁻¹' U) fun v => f (v + e)) {x : G 1}
    (hx : x ∈ G.lvlSet ((fun v => v + e) ⁻¹' U) 1) (hs : x ∈ G.smoothLvl 1) :
    derivOpAt hg hx hs = derivOpAt hf (p1b4_mem_transl hsub he hx) (ncMap_smoothLvl_add he hs) :=
  ScOperator.ext_base (by
    rw [derivOpAt_zero, derivOpAt_zero, p1b4_scDeriv_transl hU₀ hU hsub he hf.isSc1 hg.isSc1 hx])

include hU he in
/-- The translate of an sc-smooth map by a smooth point is sc-smooth. -/
theorem p1b4_isScSmooth_transl (hf : IsScSmooth U f) :
    IsScSmooth ((fun v => v + e) ⁻¹' U) fun v => f (v + e) :=
  IsScSmooth.comp (relOpen_of_isOpen (p1b4_isOpen_transl hU)).isScDomain
    (relOpen_of_isOpen hU).isScDomain hf
    (isScSmooth_add_const he (relOpen_of_isOpen (p1b4_isOpen_transl hU)).isScDomain)
    fun _ hv => hv

include hU he in
/-- **Proposition 4.7 passes to the translate.** -/
theorem p1b4_prop_4_7_transl (h : Prop_4_7 U f) :
    Prop_4_7 ((fun v => v + e) ⁻¹' U) fun v => f (v + e) := by
  refine ⟨p1b4_isScSmooth_transl hU he h.1, fun m x hx hfx => ?_⟩
  obtain ⟨z, hz⟩ := h.2 m (x + ncMap_lift he m) (p1b4_mem_transl subset_rfl he hx)
    (by rw [map_add, ncMap_toBase_lift]; exact hfx)
  refine ⟨z - ncMap_lift he (m + 1), ?_⟩
  rw [map_sub, hz, map_add, ncMap_toBase_lift, ncMap_toBase_lift, add_sub_cancel_right]

end Transl

/-! ## 2. Bullets (1) and (3) of Proposition 4.23 for the translate -/

section Par

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E F : ScBanach}

variable {U₀ U : Set ((parDom V E) 0)} (hU₀ : IsOpen U₀) (hU : IsOpen U) (hsub : U ⊆ U₀)
  {f : (parDom V E) 0 → F 0} {e : (parDom V E) 0} (he : e ∈ (parDom V E).smooth)

include hU₀ hU hsub he in
/-- **Bullets (1) and (3) of Proposition 4.23 pass to the translate** (`A = V ⊕ 0`,
`H = 0 ⊕ E`), from `f` on `U₀ ⊇ U`. -/
theorem p1b4_prop_4_23_13_transl (hf : IsScSmooth U₀ f)
    (h : Prop_4_23 U₀ f (parA V E) (parH V E) hf)
    (hg : IsScSmooth ((fun v => v + e) ⁻¹' U) fun v => f (v + e)) :
    ((∀ (x : (parDom V E) 1) (hx : x ∈ (parDom V E).lvlSet ((fun v => v + e) ⁻¹' U) 1)
        (hs : x ∈ (parDom V E).smoothLvl 1), IsScFredholm (derivOpAt hg hx hs)) ∧
      ∀ (x : (parDom V E) 1) (hx : x ∈ (parDom V E).lvlSet ((fun v => v + e) ⁻¹' U) 1)
        (hs : x ∈ (parDom V E).smoothLvl 1)
        (x' : (parDom V E) 1) (hx' : x' ∈ (parDom V E).lvlSet ((fun v => v + e) ⁻¹' U) 1)
        (hs' : x' ∈ (parDom V E).smoothLvl 1),
        scIndex (derivOpAt hg hx hs) = scIndex (derivOpAt hg hx' hs')) ∧
    (∀ (K : Submodule ℝ ((parDom V E) 0)), FiniteDimensional ℝ K → K ≤ parH V E →
      K ≤ (parDom V E).smooth →
      ∀ (m : ℕ) (p : ℕ → (parDom V E) (m + 1)) (p₀ : (parDom V E) m) (h : ℕ → (parDom V E) m)
        (y : ℕ → F m)
        (z : ℕ → F (m + 1)),
        (∀ j, (parDom V E).toBase (m + 1) (p j) ∈ parA V E ⊔ K ∧
          p j ∈ (parDom V E).lvlSet ((fun v => v + e) ⁻¹' U) (m + 1)) →
        (parDom V E).toBase m p₀ ∈ (fun v => v + e) ⁻¹' U →
        Tendsto (fun j => (parDom V E).incl m (p j)) atTop (𝓝 p₀) →
        (∀ j, h j ∈ (parDom V E).levelSub (parH V E) m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
        (∀ j, levelDeriv (scDeriv ((fun v => v + e) ⁻¹' U) fun v => f (v + e)) m (p j) (h j) =
          y j + F.incl m (z j)) →
        Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
        ∃ (h₀ : (parDom V E) m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀)) := by
  refine ⟨⟨fun x hx hs => ?_, fun x hx hs x' hx' hs' => ?_⟩, ?_⟩
  · rw [p1b4_derivOpAt_transl hU₀ hU hsub he hf hg]
    exact h.1.1 _ _ _
  · rw [p1b4_derivOpAt_transl hU₀ hU hsub he hf hg, p1b4_derivOpAt_transl hU₀ hU hsub he hf hg]
    exact h.1.2 _ _ _ _ _ _
  · intro K hK hKH hKs m q q₀ hh y z hq hq₀ hqt hH hhb hD hy hz
    have hy2 : (((0 : V), e.2) : (parDom V E) 0) ∈ (parDom V E).smooth := by
      have e1 : (((0 : V), e.2) : (parDom V E) 0) = e - ((e.1, 0) : (parDom V E) 0) :=
        Prod.ext (by simp) (by simp)
      rw [e1]
      exact (parDom V E).smooth.sub_mem he (par_mem_smooth_fst e.1)
    set K' : Submodule ℝ ((parDom V E) 0) :=
      K ⊔ Submodule.span ℝ {(((0 : V), e.2) : (parDom V E) 0)}
    have hK' : FiniteDimensional ℝ K' := Submodule.finiteDimensional_sup _ _
    have hK'H : K' ≤ parH V E := sup_le hKH ((Submodule.span_singleton_le_iff_mem _ _).2
      ⟨Submodule.mem_bot ℝ |>.2 rfl, Submodule.mem_top⟩)
    have hK's : K' ≤ (parDom V E).smooth :=
      sup_le hKs ((Submodule.span_singleton_le_iff_mem _ _).2 hy2)
    have heA : e ∈ parA V E ⊔ K' := by
      have e1 : e = ((e.1, 0) : (parDom V E) 0) + (((0 : V), e.2) : (parDom V E) 0) :=
        Prod.ext (by simp) (by simp)
      rw [e1]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨Submodule.mem_top,
        (Submodule.mem_bot ℝ).2 rfl⟩) (Submodule.mem_sup_right (Submodule.mem_sup_right
          (Submodule.mem_span_singleton_self _)))
    refine h.2.2 K' hK' hK'H hK's m (fun j => q j + ncMap_lift he (m + 1))
      (q₀ + ncMap_lift he m) hh y z (fun j => ⟨?_, p1b4_mem_transl hsub he (hq j).2⟩) ?_ ?_ hH
      hhb (fun j => ?_) hy hz
    · rw [map_add, ncMap_toBase_lift]
      exact Submodule.add_mem _
        (SetLike.le_def.1 (sup_le_sup_left (show K ≤ K' from le_sup_left) _) (hq j).1) heA
    · rw [map_add, ncMap_toBase_lift]
      exact hsub hq₀
    · refine (hqt.add_const (ncMap_lift he m)).congr fun j => ?_
      rw [map_add, ncMap_incl_lift]
    · rw [← p1b4_levelDeriv_transl hU₀ hU hsub he hf.isSc1 hg.isSc1 (hq j).2]
      exact hD j

end Par

/-! ## 3. The translate of `f(p, x) = S_p x + N(x) + c(p)` -/

section PP

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E F : ScBanach}

variable (S : V → ScOperator E F) (N : E 0 → F 0) (c : V → F 0) (e : (parDom V E) 0)

/-- **The translate of `ppMap S N c`** is `ppMap S' N' c'` with `S'_p = S_{p + y₁}`,
`N'(x) = N(x + y₂)`, `c'(p) = S_{p + y₁} y₂ + c(p + y₁)`. -/
theorem p1b4_transl_eq :
    (fun v => ppMap S N c (v + e)) =
      ppMap (fun p => S (p + e.1)) (ncMap_shift N e.2)
        (fun p => S (p + e.1) 0 e.2 + c (p + e.1)) := by
  funext v
  change S (v.1 + e.1) 0 (v.2 + e.2) + N (v.2 + e.2) + c (v.1 + e.1) =
    S (v.1 + e.1) 0 v.2 + N (v.2 + e.2) + (S (v.1 + e.1) 0 e.2 + c (v.1 + e.1))
  rw [map_add]
  abel

variable {S N c e}

/-- The translated constants have smooth values. -/
lemma p1b4_transl_c_smooth (hc : ∀ p, c p ∈ F.smooth) (he : e.2 ∈ E.smooth) (p : V) :
    S (p + e.1) 0 e.2 + c (p + e.1) ∈ F.smooth := by
  refine F.smooth.add_mem ?_ (hc _)
  refine F.mem_smooth_iff.2 fun j => ?_
  obtain ⟨z, hz⟩ := E.mem_smooth_iff.1 he j
  exact ⟨S (p + e.1) j z, by rw [(S (p + e.1)).toBase_comm, hz]⟩

/-- The translated nonlinear part is again level-wise `C^∞`. -/
lemma p1b4_transl_lac (hN : LacLvl N) (he : e.2 ∈ E.smooth) : LacLvl (ncMap_shift N e.2) :=
  ⟨ncMap_mem_shift he hN.mem, ncMap_contDiff_shift he hN.mem hN.cd⟩

end PP

/-! ## 4. The field `coord` -/

section Coord

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E F : ScBanach}

/-- **Propositions 4.7, 4.23, 4.25 for the translate of `f(p, x) = S_p x + N(x) + c(p)` at a
smooth point `y`**, with the splittings of `GWMemoir.PFCore.props`, from `P1NCProps` for `f`
on an open `U₀ ⊇ U`. -/
theorem p1b4_coord_pp {S : V → ScOperator E F} {N : E 0 → F 0} {c : V → F 0} (hN : LacLvl N)
    (hc : ∀ p, c p ∈ F.smooth) {f : (parDom V E) 0 → F 0} (hfeq : f = ppMap S N c)
    {U₀ U : Set ((parDom V E) 0)} (hU₀ : IsOpen U₀) (hU : IsOpen U) (hsub : U ⊆ U₀) {n : ℤ}
    (hP : P1NCProps U₀ f (parA V E) (parH V E) n) {e : (parDom V E) 0} (heU : e ∈ U)
    (he : e ∈ (parDom V E).smooth) :
    ∃ (A H : Submodule ℝ ((parDom V E) 0))
      (h47 : Prop_4_7 ((fun v => v + e) ⁻¹' U) fun v => f (v + e)),
      Prop_4_23 ((fun v => v + e) ⁻¹' U) (fun v => f (v + e)) A H h47.1 ∧
        Prop_4_25 ((fun v => v + e) ⁻¹' U) (fun v => f (v + e)) A H ∧
        (parDom V E).IsScSplitting A H ∧ FiniteDimensional ℝ A ∧
        ∃ B' X' : Submodule ℝ ((parDom V E) 0), (parDom V E).IsScSplitting B' X' ∧
          FiniteDimensional ℝ B' ∧ A ≤ B' ∧ X' ≤ H ∧
          LinearMap.ker (scDeriv ((fun v => v + e) ⁻¹' U) (fun v => f (v + e)) 0 :
            (parDom V E) 0 →ₗ[ℝ] F 0) ≤ B' := by
  obtain ⟨hgs, h47₀, h423₀, -, -, -⟩ := hP
  set U' := (fun v => v + e) ⁻¹' U with hU'
  have hU'o : IsOpen U' := p1b4_isOpen_transl hU
  have h47 : Prop_4_7 U' fun v => f (v + e) :=
    p1b4_prop_4_7_transl hU he (h47₀.of_subset (relOpen_of_isOpen hU).isScDomain hsub)
  have he2 : e.2 ∈ E.smooth := par_snd_mem_smooth he
  have hgeq := p1b4_transl_eq S N c e
  rw [← hfeq] at hgeq
  have h13 := p1b4_prop_4_23_13_transl hU₀ hU hsub he hgs h423₀ h47.1
  have h2 := pp_prop_4_23_2 (S := fun p => S (p + e.1)) (U := U') (p1b4_transl_lac hN he2)
    (p1b4_transl_c_smooth (S := S) hc he2)
  rw [← hgeq] at h2
  have h423 : Prop_4_23 U' (fun v => f (v + e)) (parA V E) (parH V E) h47.1 :=
    ⟨h13.1, h2, h13.2⟩
  have h425 : Prop_4_25 U' (fun v => f (v + e)) (parA V E) (parH V E) := by
    have hg' := h47.1
    rw [hgeq] at hg' ⊢
    exact pp_prop_4_25 (p1b4_transl_lac hN he2) hU'o hg'
  -- the splittings, as in `PFCore.props`
  have h0 : (0 : (parDom V E) 0) ∈ U' := by
    change (0 : (parDom V E) 0) + e ∈ U
    rw [zero_add]; exact heU
  have h01 : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet U' 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  obtain ⟨s⟩ := h423.1.1 0 h01 (parDom V E).zero_mem_smoothLvl_one
  have := s.finite_K
  have hKs : s.K ≤ (parDom V E).smooth := ((parDom V E).proposition_1_1_7_iff s.K).1 s.splitE.1
  set K' : Submodule ℝ (E 0) := s.K.map (LinearMap.snd ℝ V (E 0)) with hK'
  have hK'f : FiniteDimensional ℝ K' := by rw [hK']; infer_instance
  have hK's : K' ≤ E.smooth := by
    rintro v ⟨p, hp, rfl⟩
    exact par_snd_mem_smooth (hKs hp)
  obtain ⟨X', hX'⟩ := E.proposition_1_1_7 K' hK's
  have hB : FiniteDimensional ℝ ((⊤ : Submodule ℝ V).prod K') := by
    refine FiniteDimensional.of_injective
      ({ toFun := fun p => (p.1.1, (⟨p.1.2, p.2.2⟩ : K')), map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : (⊤ : Submodule ℝ V).prod K' →ₗ[ℝ] V × K')
      fun p q h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => (x.2 : E 0)) h
    exact Subtype.ext (Prod.ext h1 h2)
  have hAB : parA V E ≤ (⊤ : Submodule ℝ V).prod K' := Submodule.prod_mono le_rfl bot_le
  refine ⟨parA V E, parH V E, h47, h423, h425, par_isScSplitting,
    Submodule.finiteDimensional_of_le hAB, (⊤ : Submodule ℝ V).prod K', (⊥ : Submodule ℝ V).prod X',
    IsScSplitting.prod (ScBanach.const V).isScSplitting_bot_top.symm hX', hB, hAB,
    Submodule.prod_mono le_rfl le_top, fun p hp => ?_⟩
  have hp' : derivOpAt h47.1 h01 (parDom V E).zero_mem_smoothLvl_one 0 p = 0 := by
    rw [derivOpAt_zero]; exact hp
  have hpK : p ∈ s.K := by rw [s.ker_eq]; exact hp'
  exact ⟨Submodule.mem_top, ⟨p, hpK, rfl⟩⟩

end Coord

/-! ## 5. The filled section over a tree chart -/

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ
local notation "EU" => ntEuSc C

variable (hcap : NTNodeDiscs c) {r : ℝ} (hrR : r ≤ ntIdxRad C hcap)

/-- **The field `coord` for `f′` over a tree chart**: for smooth `eⱼ` and the conclusions of
step 7 for `f′` (`NTFinMainOf`, which `GWMemoir.nt_mainG` gives at the standard centres),
Propositions 4.7, 4.23, 4.25 hold for `v ↦ f′(v + y)` on `U − y` at every smooth point `y` of
`O`, with the splittings used by the proof of Proposition 4.8. -/
theorem p1b4_coord {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) {n : ℤ} {dk dK : ℕ}
    (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    ∀ y ∈ p1b3O C r, y ∈ (parDom VV EU).smooth →
      P1B3Coord (p1b3Fam C) (p1b3DB C hcap hrR).r.U (ntFillG C hcap e) y := by
  intro y hyO hys
  obtain ⟨-, hP, -⟩ := hmain
  exact p1b4_coord_pp (ntPtd_lacLvl_N C hcap)
    (fun a => (ntFib C).smooth.sub_mem (ntc_smooth C he a) (ntEAnti_smooth C he a))
    (ntFillG_eq C hcap e) (ntFin_isOpen C hcap) (p1b3DB C hcap hrR).isOpen
    (p1b3_U_sub C hcap hrR) hP (p1bg_mem_O_U (p1b3DB C hcap hrR) hyO) hys

end Tree

end GWMemoir
