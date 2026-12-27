import SFT.Filler.SectionFibreRetract
import Polyfold.Chapter5.FredholmPullbackIso
import Polyfold.Chapter3.BookGerms
import GWMemoir.G2C7

/-!
# sc-Fredholm germs of a strong bundle over a retract, at a point

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7, 3.1.11 and 3.6.3; compare Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The definition of an sc-Fredholm germ uses a strong bundle chart which maps the point to `0`. Here a strong bundle `K → O` over a retract `O` is given in coordinates in which the point is an arbitrary smooth point `c`, and
the filled section `f` belongs to a retraction `r` near `c` which may differ from the one of the bundle, but has the same image near `c`.

* `trRetr`: the translate `v ↦ r(c + v) - c`; **`scDeriv_trRetr_injective`**: `Dr(c)` is injective if `r` keeps the parameters `T` and fixes the points near `c` with the parameters of `c`.
* `RetractBundle.tr`: the bundle in the coordinates centred at `c`, with the retraction `r`; **`RetractBundle.mbLocIso_tr`**: the translation is a local strong bundle isomorphism.
* **`RetractBundle.isFilledVersion_tr`**: the conditions of a filled version.
* **`RetractBundle.isScFredholmGermTame_of_filled`**: the section is an sc-Fredholm germ at `c`, in a tame strong bundle chart, if the filled section minus an sc⁺-section is conjugate to a basic germ.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir

noncomputable section

namespace SFT.RetractBundle

variable {E F : ScBanach} {C O : Set (E 0)}

/-! ## 1. Translations -/

/-- **The translate of a retraction**: `v ↦ r(c + v) - c` on `{v | c + v ∈ U}`, for a smooth point `c` with `c + v ∈ C ↔ v ∈ C`. -/
def trRetr (r : ScRetraction E C) {c : E 0} (hc : c ∈ E.smooth) (hC : ∀ v, c + v ∈ C ↔ v ∈ C) : ScRetraction E C where
  U := {v | c + v ∈ r.U}
  toFun v := r (c + v) - c
  relOpen := by
    obtain ⟨G, hG, e⟩ := r.relOpen.relOpen
    refine ⟨r.relOpen.isPartialQuadrant, {v | c + v ∈ G}, hG.preimage (continuous_const.add continuous_id), ?_⟩
    ext v
    change c + v ∈ r.U ↔ c + v ∈ G ∧ v ∈ C
    rw [e, ← hC v]; rfl
  mapsTo v hv := by
    change c + (r (c + v) - c) ∈ r.U
    rw [add_sub_cancel]; exact r.mapsTo hv
  isScSmooth := by
    obtain ⟨G, hG, e⟩ := r.relOpen.relOpen
    have hU : IsRelOpenInQuadrant E C {v | c + v ∈ r.U} := by
      refine ⟨r.relOpen.isPartialQuadrant, {v | c + v ∈ G}, hG.preimage (continuous_const.add continuous_id), ?_⟩
      ext v
      change c + v ∈ r.U ↔ c + v ∈ G ∧ v ∈ C
      rw [e, ← hC v]; rfl
    have h1 : IsScSmooth (E := E) (F := E) {v | c + v ∈ r.U} fun v => c + v := (isScSmooth_const_of_mem_smooth hU.isScDomain hc).add hU.isScDomain (isScSmooth_id hU.isScDomain)
    exact (IsScSmooth.comp hU.isScDomain r.isScDomain r.isScSmooth h1 fun v hv => hv).sub hU.isScDomain (isScSmooth_const_of_mem_smooth hU.isScDomain hc)
  idem v hv := by
    rw [add_sub_cancel, r.idem _ hv]

section Kernel

variable (r : ScRetraction E C) {c : E 0} (hc : c ∈ E.smooth) (hC : ∀ v, c + v ∈ C ↔ v ∈ C) (hcr : c ∈ r.retract)

include hcr in
lemma zero_mem_trRetr : (0 : E 0) ∈ (trRetr r hc hC).U := by
  change c + 0 ∈ r.U
  rw [add_zero]; exact r.retract_subset hcr

include hcr in
/-- **The linearization at the centre is injective** if `r` keeps the parameters `T` and fixes the points `c + v`, `T v = 0`, near `c`: let `S v = v` if `T v = 0`, and let `c + t S(w)` be in the image of `r` for small `t > 0`. Then `Dr(c) v = 0` implies `v = 0`. -/
theorem scDeriv_trRetr_injective {G : ScBanach} (T : ScOperator E G) (S : ScOperator E E) (hT : ∀ u ∈ r.U, T 0 (r u) = T 0 u) (hTS : ∀ v, T 0 v = 0 → S 0 v = v)
    (hS : ∀ w, ∀ᶠ t : ℝ in 𝓝[>] 0, c + t • S 0 w ∈ r.retract) {v : E 0} (hv : scDeriv (trRetr r hc hC).U (trRetr r hc hC) (0 : E 1) v = 0) : v = 0 := by
  set r' := trRetr r hc hC with hr'
  set A := scDeriv r'.U r' (0 : E 1) with hA
  have h0 : (0 : E 1) ∈ E.lvlSet r'.U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact zero_mem_trRetr r hc hC hcr
  have hD := (r'.isScSmooth.isSc1.isSc1With_scDeriv).hasFDerivWithinAt 0 h0
  have hdense : DenseRange (E.toBase 1) := E.denseRange_inclK 0 1
  -- the parameters
  have e1 : ∀ v, T 0 (A v) = T 0 v := by
    have h1 : HasFDerivWithinAt (fun x : E 1 => T 0 (E.toBase 1 x)) ((T 0).comp (A.comp (E.toBase 1))) (E.lvlSet r'.U 1) 0 := by
      refine ((T 0).hasFDerivAt.comp_hasFDerivWithinAt (0 : E 1) hD).congr (fun x hx => ?_) ?_
      · change _ = T 0 (r (c + E.toBase 1 x) - c)
        rw [map_sub, hT _ hx, map_add, add_sub_cancel_left]
      · change _ = T 0 (r (c + E.toBase 1 0) - c)
        rw [map_sub, hT _ h0, map_add, add_sub_cancel_left]
    have h2 : HasFDerivWithinAt (fun x : E 1 => T 0 (E.toBase 1 x)) ((T 0).comp (E.toBase 1)) (E.lvlSet r'.U 1) 0 := ((T 0).comp (E.toBase 1)).hasFDerivWithinAt
    have h3 := (r'.isScDomain.uniqueDiffWithinAt 1 0 h0).eq h1 h2
    exact fun v => congrFun (hdense.equalizer ((T 0).continuous.comp A.continuous) (T 0).continuous (funext fun x => DFunLike.congr_fun h3 x)) v
  -- the fixed points
  have e2 : ∀ w, A (S 0 w) = S 0 w := by
    refine fun w => congrFun (hdense.equalizer (A.continuous.comp (S 0).continuous) (S 0).continuous (funext fun w => ?_)) w
    change A (S 0 (E.toBase 1 w)) = S 0 (E.toBase 1 w)
    rw [← S.toBase_comm]
    set y := S 1 w
    let B : Set ℝ := {t | c + t • E.toBase 1 y ∈ r.retract}
    have hB : B ∈ 𝓝[>] (0 : ℝ) := by
      filter_upwards [hS (E.toBase 1 w)] with t ht
      rw [← S.toBase_comm] at ht; exact ht
    have h1 : HasDerivWithinAt (fun t : ℝ => t • y) y B 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).hasDerivWithinAt
    have h2 : MapsTo (fun t : ℝ => t • y) B (E.lvlSet r'.U 1) := fun t ht => by
      rw [ScBanach.mem_lvlSet, map_smul]; exact r.retract_subset ht
    have h3 := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) hD h1 h2 (zero_smul ℝ y).symm
    have h4 : HasDerivWithinAt (fun t : ℝ => t • E.toBase 1 y) (E.toBase 1 y) B 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (E.toBase 1 y)).hasDerivWithinAt
    have h5 : HasDerivWithinAt (fun t : ℝ => t • E.toBase 1 y) (A (E.toBase 1 y)) B 0 := by
      refine h3.congr (fun t ht => ?_) ?_
      · change _ = r (c + E.toBase 1 (t • y)) - c
        rw [map_smul, r.apply_eq_self_of_mem_retract ht, add_sub_cancel_left]
      · change _ = r (c + E.toBase 1 ((0 : ℝ) • y)) - c
        rw [zero_smul, zero_smul, map_zero, add_zero, r.apply_eq_self_of_mem_retract hcr, sub_self]
    have hu : UniqueDiffWithinAt ℝ B 0 := (uniqueDiffWithinAt_Ioi (0 : ℝ)).mono_nhds (le_inf inf_le_left (le_principal_iff.2 hB) |>.trans (le_of_eq rfl))
    exact hu.eq_deriv _ h5 h4
  have h1 : T 0 v = 0 := by rw [← e1 v, hv, map_zero]
  rw [← hTS v h1, ← e2, hTS v h1, hv]

end Kernel

/-! ## 2. The bundle in the coordinates centred at the point -/

section Translate

variable (D : RetractBundle E F C O) (r : ScRetraction E C) {c : E 0} (hc : c ∈ E.smooth) (hC : ∀ v, c + v ∈ C ↔ v ∈ C) (hrO : r.retract ⊆ O)

lemma gam_mem' {u : E 0} (hu : u ∈ O) (ξ : F 0) : D.gam u ξ ∈ D.fib ⟨u, hu⟩ := by
  have h1 := D.gam_mem (D.mem_U hu) ξ
  rw [mem_fib] at h1 ⊢
  simpa only [D.base_eq hu] using h1

lemma gam_gam {u : E 0} (hu : u ∈ O) (ξ : F 0) : D.gam u (D.gam u ξ) = D.gam u ξ := D.gam_fib (D.gam_mem' hu ξ)

/-- **The translated bundle**: the strong bundle retraction `(v, ξ) ↦ (r(c + v) - c, Γ(r(c + v)) ξ)`. -/
def tr : RetractBundle E F C (trRetr r hc hC).retract :=
  ofFibMap (trRetr r hc hC) rfl (fun v => D.gam (r (c + v)))
    (by
      have hU := (trRetr r hc hC).relOpen
      have h1 : IsScSmooth (E := E) (F := E) (trRetr r hc hC).U fun v => c + v := (isScSmooth_const_of_mem_smooth hU.isScDomain hc).add hU.isScDomain (isScSmooth_id hU.isScDomain)
      have h2 := ScFibMap.comp hU D.relOpen (IsScSmooth.comp hU.isScDomain r.isScDomain r.isScSmooth h1 fun v hv => hv) (fun v hv => D.mem_U (hrO (r.apply_mem_retract hv))) D.scFibMap_gam (ScFibMap.const hU (ScOperator.id F))
      exact h2.congr hU fun _ _ => ContinuousLinearMap.ext fun _ => rfl)
    (fun v hv => by
      change D.gam (r (c + (r (c + v) - c))) = _
      rw [add_sub_cancel, r.idem _ hv])
    fun v hv ξ => D.gam_gam (hrO (r.apply_mem_retract hv)) ξ

lemma mem_trRetr_retract {v : E 0} : v ∈ (trRetr r hc hC).retract ↔ c + v ∈ r.retract := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    change c + (r (c + w) - c) ∈ _
    rw [add_sub_cancel]; exact r.apply_mem_retract hw
  · intro h
    refine ⟨v, r.retract_subset h, ?_⟩
    change r (c + v) - c = v
    rw [r.apply_eq_self_of_mem_retract h, add_sub_cancel_left]

lemma tr_R {v : E 0} (ξ : F 0) : (D.tr r hc hC hrO).R (v, ξ) = (r (c + v) - c, D.gam (r (c + v)) ξ) := rfl

/-- The fibre over `v` is the fibre over `c + v`. -/
lemma mem_fib_tr {v : (trRetr r hc hC).retract} {ξ : F 0} : ξ ∈ (D.tr r hc hC hrO).fib v ↔ ξ ∈ D.fib ⟨c + v, hrO ((mem_trRetr_retract r hc hC).1 v.2)⟩ := by
  have h1 := (mem_trRetr_retract r hc hC).1 v.2
  rw [mem_fib, tr_R, r.apply_eq_self_of_mem_retract h1, D.gam_apply (D.mem_U (hrO h1)), mem_fib]

variable (hcr : c ∈ r.retract) (hrU : r.U ∩ O ⊆ r.retract)

/-- The centre of the translated bundle. -/
def trZero : (trRetr r hc hC).retract := ⟨0, (mem_trRetr_retract r hc hC).2 (by rw [add_zero]; exact hcr)⟩

open scoped Classical in
/-- The translation `x ↦ x - c` of the bases, defined for `x ∈ U`. -/
def trMap (x : ULift.{1} O) : ULift.{1} (trRetr r hc hC).retract :=
  if hx : x.down.1 ∈ r.U then ULift.up ⟨x.down.1 - c, (mem_trRetr_retract r hc hC).2 (by rw [add_sub_cancel]; exact hrU ⟨hx, x.down.2⟩)⟩ else ULift.up (trZero r hc hC hcr)

/-- The inverse `v ↦ c + v`. -/
def trInv (x : ULift.{1} (trRetr r hc hC).retract) : ULift.{1} O := ULift.up ⟨c + x.down.1, hrO ((mem_trRetr_retract r hc hC).1 x.down.2)⟩

/-- The part of `O` in the domain of `r`. -/
def trDom : Set (ULift.{1} O) := {x | x.down.1 ∈ r.U}

lemma isOpen_trDom (hOC : O ⊆ C) : IsOpen (trDom (O := O) r) := by
  obtain ⟨G, hG, e⟩ := r.relOpen.relOpen
  have h1 : trDom (O := O) r = {x | x.down.1 ∈ G} := by
    ext x
    change x.down.1 ∈ r.U ↔ _
    rw [e]; exact ⟨fun h => h.1, fun h => ⟨h, hOC x.down.2⟩⟩
  rw [h1]
  exact hG.preimage (continuous_subtype_val.comp continuous_uliftDown)

lemma trMap_down {x : ULift.{1} O} (hx : x ∈ trDom (O := O) r) : (trMap r hc hC hcr hrU x).down.1 = x.down.1 - c := by
  unfold trMap; rw [dif_pos (show x.down.1 ∈ r.U from hx)]

open scoped Classical in
/-- The translation of the total spaces. -/
def trTot (k : D.Total) : (D.tr r hc hC hrO).Total :=
  if hk : k.down.1.1 ∈ r.U then ULift.up ⟨(k.down.1.1 - c, k.down.1.2), ((D.tr r hc hC hrO).mem_K_iff_fib ((mem_trRetr_retract r hc hC).2 (by rw [add_sub_cancel]; exact hrU ⟨hk, k.down.2.1⟩))).2
    ((D.mem_fib_tr r hc hC hrO).2 (by
      have h1 := (D.mem_K_iff_fib k.down.2.1).1 k.down.2
      rw [mem_fib] at h1 ⊢
      simpa only [add_sub_cancel] using h1))⟩
  else ULift.up ⟨_, (D.tr r hc hC hrO).zero_mem_K (trZero r hc hC hcr)⟩

lemma trTot_down {k : D.Total} (hk : D.proj k ∈ trDom (O := O) r) : (D.trTot r hc hC hrO hcr hrU k).down.1 = (k.down.1.1 - c, k.down.1.2) := by
  unfold trTot; rw [dif_pos (show k.down.1.1 ∈ r.U from hk)]

lemma trTotInv_mem {p : E 0 × F 0} (hp : p ∈ (D.tr r hc hC hrO).K) : (c + p.1, p.2) ∈ D.K := by
  have h1 := hrO ((mem_trRetr_retract r hc hC).1 hp.1)
  exact (D.mem_K_iff_fib h1).2 ((D.mem_fib_tr r hc hC hrO (v := ⟨p.1, hp.1⟩)).1 (((D.tr r hc hC hrO).mem_K_iff_fib hp.1).1 hp))

/-- The inverse of the total spaces. -/
def trTotInv (k : (D.tr r hc hC hrO).Total) : D.Total :=
  ULift.up ⟨(c + k.down.1.1, k.down.1.2), D.trTotInv_mem r hc hC hrO k.down.2⟩

variable (o₀ : O)

/-- **The translation is a local strong bundle isomorphism.** -/
theorem mbLocIso_tr (hOC : O ⊆ C) : MBLocIso (D.bundle o₀) ((D.tr r hc hC hrO).bundle (trZero r hc hC hcr)) (trMap r hc hC hcr hrU) (D.trTot r hc hC hrO hcr hrU) (trDom r) univ := by
  have hU' := (trRetr r hc hC).relOpen
  have s1 : IsScSmooth (E := E) (F := E) r.U fun x => x - c := (isScSmooth_id r.isScDomain).sub r.isScDomain (isScSmooth_const_of_mem_smooth r.isScDomain hc)
  have s2 : IsScSmooth (E := E) (F := E) (trRetr r hc hC).U fun v => c + v := (isScSmooth_const_of_mem_smooth hU'.isScDomain hc).add hU'.isScDomain (isScSmooth_id hU'.isScDomain)
  have hO := isOpen_trDom (O := O) r hOC
  have hd : (saUPolyR D.isScRetract o₀).IsScDiffeoOn (saUPolyR (D.tr r hc hC hrO).isScRetract (trZero r hc hC hcr)) (trMap r hc hC hcr hrU) (trInv r hc hC hrO) (trDom r) univ :=
    { isScSmoothOn := isScSmoothOn_of_ambient _ _ o₀ _ r.relOpen s1 hO (fun x hx => hx) fun x hx => trMap_down r hc hC hcr hrU hx
      isScSmoothOn_inv := isScSmoothOn_of_ambient _ _ _ o₀ hU' s2 isOpen_univ (fun x _ => (trRetr r hc hC).retract_subset x.down.2) fun _ _ => rfl
      mapsTo := mapsTo_univ _ _
      mapsTo_inv := fun x _ => r.retract_subset ((mem_trRetr_retract r hc hC).1 x.down.2)
      left_inv := fun x hx => ULift.ext _ _ (Subtype.ext (by change c + (trMap r hc hC hcr hrU x).down.1 = _; rw [trMap_down r hc hC hcr hrU hx, add_sub_cancel]))
      right_inv := fun x _ => ULift.ext _ _ (Subtype.ext (by
        refine (trMap_down r hc hC hcr hrU (r.retract_subset ((mem_trRetr_retract r hc hC).1 x.down.2))).trans ?_
        change c + x.down.1 - c = _; rw [add_sub_cancel_left])) }
  refine mbLocIso (D := D) (D' := D.tr r hc hC hrO) o₀ (trZero r hc hC hcr) hd r.relOpen (fun x hx => hx) (ScFibMap.const r.relOpen (ScOperator.id F)) (M' := D.trTotInv r hc hC hrO) (fun k hk => ?_) hU'
    (fun x _ => (trRetr r hc hC).retract_subset x.down.2) (ScFibMap.const hU' (ScOperator.id F)) (fun k _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
  rw [D.trTot_down r hc hC hrO hcr hrU hk, trMap_down r hc hC hcr hrU hk]; rfl

/-- It is linear on the fibres. -/
theorem fibLin_tr : G2cFibLin D.proj (D.tr r hc hC hrO).proj (trMap r hc hC hcr hrU) (D.trTot r hc hC hrO hcr hrU) (trDom r) := by
  intro x hx
  have hp : ∀ k : D.proj ⁻¹' {x}, D.proj k.1 ∈ trDom (O := O) r := fun k => by rw [show D.proj k.1 = x from k.2]; exact hx
  have hv : ∀ k : D.proj ⁻¹' {x}, (D.tr r hc hC hrO).proj (D.trTot r hc hC hrO hcr hrU k) = trMap r hc hC hcr hrU x := fun k => ULift.ext _ _ (Subtype.ext (by
    change (D.trTot r hc hC hrO hcr hrU k.1).down.1.1 = _
    rw [D.trTot_down r hc hC hrO hcr hrU (hp k), trMap_down r hc hC hcr hrU hx]
    exact congrArg (fun z : ULift.{1} O => z.down.1 - c) (show D.proj k.1 = x from k.2)))
  have hext : ∀ a b : (D.tr r hc hC hrO).proj ⁻¹' {trMap r hc hC hcr hrU x}, (a.1.down.1).2 = (b.1.down.1).2 → a = b := fun a b h => ((D.tr r hc hC hrO).fibEquiv _).injective (Subtype.ext h)
  have L := D.isLinearMap_fib x
  have L' := (D.tr r hc hC hrO).isLinearMap_fib (trMap r hc hC hcr hrU x)
  have hs : ∀ k : D.proj ⁻¹' {x}, ((fiberMapOf D.proj (D.tr r hc hC hrO).proj (D.trTot r hc hC hrO hcr hrU) hv k).1.down.1).2 = (k.1.down.1).2 := fun k => (congrArg Prod.snd (D.trTot_down r hc hC hrO hcr hrU (hp k))).trans rfl
  refine ⟨hv, fun a b => hext _ _ ?_, fun t a => hext _ _ ?_⟩
  · exact (hs (a + b)).trans ((L.map_add a b).trans ((congrArg₂ (· + ·) (hs a) (hs b)).symm.trans (L'.map_add _ _).symm))
  · exact (hs (t • a)).trans ((L.map_smul t a).trans ((congrArg (t • ·) (hs a)).symm.trans (L'.map_smul _ _).symm))

/-! ## 3. The germ -/

variable {s : E 0 → F 0} (hs : ∀ u ∈ O, D.R (u, s u) = (u, s u))

include hs in
lemma tr_sec : ∀ v ∈ (trRetr r hc hC).retract, (D.tr r hc hC hrO).R (v, s (c + v)) = (v, s (c + v)) := fun v hv => by
  have h1 := (mem_trRetr_retract r hc hC).1 hv
  rw [tr_R, r.apply_eq_self_of_mem_retract h1, add_sub_cancel_left, D.gam_apply (D.mem_U (hrO h1)), hs _ (hrO h1)]

/-- The section in the centred coordinates. -/
theorem trTot_sec : ∀ x ∈ trDom (O := O) r, D.trTot r hc hC hrO hcr hrU (D.sec hs x) = (D.tr r hc hC hrO).sec (D.tr_sec r hc hC hrO hs) (trMap r hc hC hcr hrU x) := fun x hx => by
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [D.trTot_down r hc hC hrO hcr hrU (show D.proj (D.sec hs x) ∈ _ from hx)]
  change (x.down.1 - c, s x.down.1) = ((trMap r hc hC hcr hrU x).down.1, s (c + (trMap r hc hC hcr hrU x).down.1))
  rw [trMap_down r hc hC hcr hrU hx, add_sub_cancel]

variable {f : E 0 → F 0} (hf : IsScSmooth r.U f) (heq : ∀ p ∈ r.retract, f p = s p)
  (hfix : ∀ p ∈ r.U, D.gam (r p) (f p) = f p → p ∈ r.retract) (hker : ∀ v, scDeriv (trRetr r hc hC).U (trRetr r hc hC) (0 : E 1) v = 0 → v = 0) (hfib : ∀ ξ, D.gam c ξ = ξ)

include hf heq hfix hker hfib hcr hs in
/-- **The conditions of a filled version** (HWZ, Definition 3.1.7) for `v ↦ f(c + v)`: `f` is the section on the image of `r`; if `f(p)` is in the fibre over `r(p)`, then `p` is in the image of `r`; at the centre `Dr(c)` is
injective and the fibre is the whole space, so that both sides of the condition on the linearization are zero. -/
theorem isFilledVersion_tr (h0 : (0 : E 0) ∈ (trRetr r hc hC).U) {fb : E 0 → F 0} (hfb : ∀ v ∈ (trRetr r hc hC).retract, fb v = s (c + v)) :
    IsFilledVersion (D.tr r hc hC hrO).relOpen (D.tr r hc hC hrO).isRetraction h0 fb fun v => f (c + v) := by
  have hU := (trRetr r hc hC).relOpen
  have h1 : IsScSmooth (E := E) (F := E) (trRetr r hc hC).U fun v => c + v := (isScSmooth_const_of_mem_smooth hU.isScDomain hc).add hU.isScDomain (isScSmooth_id hU.isScDomain)
  have hg : IsScSmooth (E := E) (F := F) (trRetr r hc hC).U fun v => f (c + v) := IsScSmooth.comp hU.isScDomain r.isScDomain hf h1 fun v hv => hv
  refine ⟨hg, ⟨Eventually.of_forall fun v hv => ?_, Eventually.of_forall fun v hv e => ?_, (fillDefect_isScSmooth (D.tr r hc hC hrO).relOpen (D.tr r hc hC hrO).isRetraction hg).isSc1, ?_⟩⟩
  · have h2 : v ∈ (trRetr r hc hC).retract := hv
    rw [hfb v h2, heq _ ((mem_trRetr_retract r hc hC).1 h2)]
  · refine (mem_trRetr_retract r hc hC).2 (hfix _ hv ?_)
    have h2 : f (c + v) = D.gam (r (c + (r (c + v) - c))) (f (c + v)) := e
    rw [add_sub_cancel, r.idem _ hv] at h2
    exact h2.symm
  · have k1 : ∀ v ∈ LinearMap.ker ((scDeriv (D.tr r hc hC hrO).U (StrongRetr.r (D.tr r hc hC hrO).R) (0 : E 1) : E 0 →L[ℝ] E 0) : E 0 →ₗ[ℝ] E 0), v = 0 := fun v hv => hker v hv
    have k2 : ∀ ξ ∈ LinearMap.ker ((StrongRetr.ρCLM (D.tr r hc hC hrO).isRetraction h0 : F 0 →L[ℝ] F 0) : F 0 →ₗ[ℝ] F 0), ξ = 0 := fun ξ hξ => by
      have h2 : D.gam (r (c + 0)) ξ = 0 := hξ
      rw [add_zero, r.apply_eq_self_of_mem_retract hcr, hfib] at h2
      exact h2
    have i1 : Subsingleton (LinearMap.ker ((scDeriv (D.tr r hc hC hrO).U (StrongRetr.r (D.tr r hc hC hrO).R) (0 : E 1) : E 0 →L[ℝ] E 0) : E 0 →ₗ[ℝ] E 0)) := ⟨fun a b => Subtype.ext (by rw [k1 a a.2, k1 b b.2])⟩
    have i2 : Subsingleton (LinearMap.ker ((StrongRetr.ρCLM (D.tr r hc hC hrO).isRetraction h0 : F 0 →L[ℝ] F 0) : F 0 →ₗ[ℝ] F 0)) := ⟨fun a b => Subtype.ext (by rw [k2 a a.2, k2 b b.2])⟩
    refine ⟨⟨LinearEquiv.ofSubsingleton _ _, continuous_of_const fun _ _ => Subsingleton.elim _ _, continuous_of_const fun _ _ => Subsingleton.elim _ _⟩, fun v => ?_⟩
    rw [Subsingleton.elim v 0, map_zero]
    simp

variable {s₁ : E 0 → F 1} (hs₁ : IsScSmooth (E := E) (F := F.shift) (trRetr r hc hC).U s₁) (h01 : F.toBase 1 (s₁ 0) = f c)
  (hconj : IsConjugateToBasicGerm (trRetr r hc hC).U fun v => f (c + v) - F.toBase 1 (s₁ v))

include hf heq hfix hker hfib hcr hs hs₁ h01 hconj in
/-- **The germ in the centred coordinates**, with a tame base retraction if `r` is tame. -/
theorem isScFredholmGermTameWholeChart_tr (ht : (trRetr r hc hC).IsTame) :
    ((D.tr r hc hC hrO).bundle (trZero r hc hC hcr)).IsScFredholmGermTameWholeChart ((D.tr r hc hC hrO).sec (D.tr_sec r hc hC hrO hs)) (ULift.up (trZero r hc hC hcr)) := by
  have h0 : (0 : E 0) ∈ (trRetr r hc hC).U := zero_mem_trRetr r hc hC hcr
  have hz : (0 : E 0) ∈ E.smooth := E.mem_smooth_iff.2 fun m => ⟨0, map_zero _⟩
  have hch := (D.tr r hc hC hrO).isChart_chart (trZero r hc hC hcr)
  refine ⟨(MPolyfold.mem_smoothSet_iff_of_isChart ((saUPolyR _ _).isChart_of_mem (mem_singleton _)) (mem_univ _)).2 hz, (D.tr r hc hC hrO).chart (trZero r hc hC hcr), ⟨hch, ht.congr rfl fun _ _ => rfl⟩, mem_univ _, rfl, h0, fun v : E 0 => f (c + v), s₁, ?_, hs₁, ?_, hconj⟩
  · refine D.isFilledVersion_tr r hc hC hrO hcr hs hf heq hfix hker hfib h0 fun v hv => ?_
    have h1 : (saURetractChart (D.tr r hc hC hrO).isScRetract (trZero r hc hC hcr)).toPartialEquiv.symm v = ULift.up ⟨v, hv⟩ := dif_pos hv
    change (((D.tr r hc hC hrO).sec (D.tr_sec r hc hC hrO hs) ((saURetractChart (D.tr r hc hC hrO).isScRetract (trZero r hc hC hcr)).toPartialEquiv.symm v)).down : E 0 × F 0).2 = _
    rw [h1]; rfl
  · exact h01.trans (congrArg f (add_zero c).symm)

include hf heq hfix hker hfib hs hs₁ h01 hconj hrU in
/-- **An sc-Fredholm germ** (HWZ, Definitions 3.1.11 and 3.6.3) of a section `s` of a strong bundle `K → O` over a retract, at a point `c`. Let `r` be an sc-smooth retraction near `c` onto a neighbourhood of `c` in `O`, tame after the
translation, and `f` an sc-smooth map near `c` with values in the fibre `F` of the ambient bundle, such that

* `f = s` on `O`;
* if `f(p)` lies in the fibre over `r(p)`, then `p ∈ O`;
* `Dr(c)` is injective, and the fibre over `c` is `F`;
* `v ↦ f(c + v) - s₁(v)` is conjugate to a basic germ for an sc⁺-section `s₁` with `s₁(0) = f(c)`.

Then `s` is an sc-Fredholm germ at `c`, in a tame strong bundle chart. -/
theorem isScFredholmGermTame_of_filled (hOC : O ⊆ C) (ht : (trRetr r hc hC).IsTame) : (D.bundle o₀).IsScFredholmGermTame (D.sec hs) (ULift.up ⟨c, hrO hcr⟩) := by
  have h1 := (D.isScFredholmGermTameWholeChart_tr r hc hC hrO hcr hs hf heq hfix hker hfib hs₁ h01 hconj ht).isScFredholmGermTame
  let L := (D.mbLocIso_tr r hc hC hrO hcr hrU o₀ hOC).toLocalIso (D.fibLin_tr r hc hC hrO hcr hrU)
  have hx : (ULift.up ⟨c, hrO hcr⟩ : ULift.{1} O) ∈ trDom (O := O) r := r.retract_subset hcr
  refine L.isScFredholmGermTame (g2c_eqOn_of_comm L (fun _ => rfl) (D.trTot_sec r hc hC hrO hcr hrU hs)) (fun _ => rfl) hx ?_
  have h2 : L.ϕ (ULift.up ⟨c, hrO hcr⟩) = ULift.up (trZero r hc hC hcr) := ULift.ext _ _ (Subtype.ext ((trMap_down r hc hC hcr hrU hx).trans (sub_self c)))
  rw [h2]
  exact h1

end Translate
end SFT.RetractBundle
