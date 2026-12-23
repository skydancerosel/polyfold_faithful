import GWMemoir.P1Kv5

/-!
# The coordinate change of the memoir's charts, uniformly in the centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.10.

* **`p1kv_geo`**: let `X_z(p) = A_z · ex_{f(z)}(p)`, let `y` be a continuous section of `f*TS²` and
  `L` a local addition which is affine in the right charts at the nodal points.  There are functions
  `n`, `m`, smooth on all of `S × (ℝ³ × ℝ³)`, zero for `z` near the nodal points and for zero
  arguments, and `ρ > 0`, such that for all `p`, `v` with `|p - y(z)| < ρ`, `|v| < ρ`
  `exp_{X(p)}(Θ_p v) = X(p + v + n(z, p, v))` and `exp_{X(p)}(Θ_p(v + m(z, p, v))) = X(p + v)`;
* `p1kv_cut`: the cut-off near the graph of a continuous section.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "𝐈₃" => ModelWithCorners.prod 𝓘(ℝ, E2) 𝓘(ℝ, E3)
local notation "𝐈₆" => ModelWithCorners.prod 𝓘(ℝ, E2) 𝓘(ℝ, E3 × E3)

section Geo

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S]
  [CompactSpace S] [T2Space S]

/-- **The cut-off near a graph.**  Let `U` be open and contain the graph `z ↦ (z, (Y(z), 0))`.
There is a smooth `κ` which is `1` near the graph, uniformly, and `0` near the complement of `U`. -/
theorem p1kv_cut {Y : S → E3} (hY : Continuous Y) {U : Set (S × (E3 × E3))} (hU : IsOpen U)
    (hYU : ∀ z, (z, (Y z, 0)) ∈ U) : ∃ κ : S × (E3 × E3) → ℝ, ContMDiff 𝐈₆ 𝓘(ℝ) ∞ κ ∧
      (∀ x ∉ U, ∀ᶠ x' in 𝓝 x, κ x' = 0) ∧
      ∃ ρ > 0, ∀ z (P V : E3), ‖P - Y z‖ < ρ → ‖V‖ < ρ → κ (z, (P, V)) = 1 ∧ (z, (P, V)) ∈ U := by
  set K : Set (S × (E3 × E3)) := range fun z => (z, (Y z, (0 : E3))) with hK
  have hKc : IsCompact K :=
    isCompact_range (continuous_id.prodMk (hY.prodMk continuous_const))
  have hKU : K ⊆ U := by rintro _ ⟨z, rfl⟩; exact hYU z
  obtain ⟨u, hu, hKu, huU⟩ := normal_exists_closure_subset hKc.isClosed hU hKU
  obtain ⟨κ, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝐈₆
    hKc.isClosed (t := closure u) (hKu.trans (interior_maximal subset_closure hu))
  obtain ⟨O, hKO, hO, hO1⟩ : ∃ O, K ⊆ O ∧ IsOpen O ∧ ∀ x ∈ O, κ x = 1 := by
    obtain ⟨O, hO, hKO, h⟩ := mem_nhdsSet_iff_exists.1 h1
    exact ⟨O, hKO, hO, h⟩
  refine ⟨κ, κ.contMDiff, fun x hx => ?_, ?_⟩
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hx (huU h)] with x' hx'
    exact h2 x' hx'
  · set Φ : S × (E3 × E3) → S × (E3 × E3) := fun x => (x.1, (Y x.1 + x.2.1, x.2.2)) with hΦ
    have hΦc : Continuous Φ := continuous_fst.prodMk
      (((hY.comp continuous_fst).add (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
    have hW : IsOpen (Φ ⁻¹' (O ∩ U)) := (hO.inter hU).preimage hΦc
    obtain ⟨a, v, -, hv, ha, h0, hav⟩ := generalized_tube_lemma (s := (univ : Set S)) isCompact_univ
      (t := {((0 : E3), (0 : E3))}) isCompact_singleton hW (by
        rintro ⟨z, w⟩ ⟨-, hw⟩
        obtain rfl : w = (0, 0) := hw
        change (z, (Y z + 0, (0 : E3))) ∈ O ∩ U
        rw [add_zero]
        exact ⟨hKO ⟨z, rfl⟩, hYU z⟩)
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hv _ (h0 (mem_singleton _))
    refine ⟨ρ, hρ, fun z P V hP hV => ?_⟩
    have h3 : (z, (P - Y z, V)) ∈ Φ ⁻¹' (O ∩ U) := hav ⟨ha (mem_univ _), hb (by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt hP hV)⟩
    have h4 : Φ (z, (P - Y z, V)) = (z, (P, V)) := by
      change (z, (Y z + (P - Y z), V)) = _
      rw [add_sub_cancel]
    rw [mem_preimage, h4] at h3
    exact ⟨hO1 _ h3.1, h3.2⟩

variable {f : S → S2} (hf : ContMDiff 𝐈 𝐈 ∞ f) {A : S → p1Conf3} (hA : ContMDiff 𝐈 p1I3 ∞ A)
  {L : LocalAddition E2 S2}

include hf hA in
/-- `D X_z(P)` depends only on the tangential part. -/
lemma p1kvT_proj (z : S) (p : E2) (V : E3) :
    p1kvT f A z (incD (f z) p) (incD (f z) (retrD (f z) V)) = p1kvT f A z (incD (f z) p) V := by
  set Pi : E3 →L[ℝ] E3 := (incD (f z)).comp (retrD (f z)) with hPi
  have e0 : Pi (incD (f z) p) = incD (f z) p := congrArg (incD (f z)) (retrD_incD _ _)
  have h1 := p1kvB_deriv hf hA z (Pi (incD (f z) p))
  have h2 := h1.comp (incD (f z) p) Pi.hasFDerivAt
  have e : (fun P => ((p1kvB f A z P : S2) : E3)) ∘ Pi = fun P => ((p1kvB f A z P : S2) : E3) :=
    funext fun P => congrArg (fun q : S2 => (q : E3)) (p1kvB_tan z P)
  rw [e, e0] at h2
  exact congrArg (fun T : E3 →L[ℝ] E3 => T V) (h2.unique (p1kvB_deriv hf hA z (incD (f z) p)))

/-! ## The two functions -/

section Fun

variable (f A L)

/-- `X⁻¹(exp_{X(P)}(Θ V)) - P - V`. -/
def p1kvN0 (x : S × (E3 × E3)) : E3 := p1kvK f A x.1 (p1kvG f A L x.1 x.2.1 x.2.2 : S2) -
  p1wiP (f x.1 : E3) x.2.1 - p1wiP (f x.1 : E3) x.2.2

/-- `Θ⁻¹(exp_{X(P)}⁻¹(X(P + V))) - V`, `J` the inverse of `exp`. -/
def p1kvM0 (J : S2 → S2 → E3) (x : S × (E3 × E3)) : E3 :=
  fderiv ℝ (p1kvK f A x.1) ((p1kvB f A x.1 x.2.1 : S2) : E3)
    (J (p1kvB f A x.1 x.2.1) (p1kvB f A x.1 (x.2.1 + x.2.2))) - p1wiP (f x.1 : E3) x.2.2

/-- The points where both are smooth. -/
def p1kvD (Ω : Set (S2 × S2)) : Set (S × (E3 × E3)) :=
  {x | p1MobInv (A x.1) (p1kvG f A L x.1 x.2.1 x.2.2) ∈ p1NLocImg (f x.1)} ∩
    {x | (p1kvB f A x.1 x.2.1, p1kvB f A x.1 (x.2.1 + x.2.2)) ∈ Ω}

end Fun

include hf hA in
lemma p1kv_B1 : ContMDiff 𝐈₆ 𝐈 ∞ fun x : S × (E3 × E3) => p1kvB f A x.1 x.2.1 :=
  ContMDiff.comp (g := fun p : S × E3 => p1kvB f A p.1 p.2)
    (f := fun x : S × (E3 × E3) => (x.1, x.2.1)) (p1kvB_smooth hf hA)
    (contMDiff_fst.prodMk (contDiff_fst.contMDiff.comp contMDiff_snd))

include hf hA in
lemma p1kv_B2 : ContMDiff 𝐈₆ 𝐈 ∞ fun x : S × (E3 × E3) => p1kvB f A x.1 (x.2.1 + x.2.2) :=
  ContMDiff.comp (g := fun p : S × E3 => p1kvB f A p.1 p.2)
    (f := fun x : S × (E3 × E3) => (x.1, x.2.1 + x.2.2)) (p1kvB_smooth hf hA)
    (contMDiff_fst.prodMk ((contDiff_fst.add contDiff_snd).contMDiff.comp contMDiff_snd))

include hf hA in
lemma isOpen_p1kvD (hO : L.O = univ) {Ω : Set (S2 × S2)} (hΩ : IsOpen Ω) :
    IsOpen (p1kvD f A L Ω) := by
  have hcenc : Continuous fun q : S2 => p1lCen (q : E3) := continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (g := p1lCen) (contDiffAt_p1lCen q).continuousAt
      continuous_subtype_val.continuousAt
  refine IsOpen.inter ?_ (hΩ.preimage
    ((p1kv_B1 hf hA).continuous.prodMk (p1kv_B2 hf hA).continuous))
  have h1 : Continuous fun x : S × (E3 × E3) =>
      p1MobInv (A x.1) (p1kvG f A L x.1 x.2.1 x.2.2) := by
    refine ContMDiff.continuous (I := 𝐈₆) (I' := 𝐈) (n := ∞) fun x => ?_
    exact p1hd_mobInv_smoothAt (c := fun x : S × (E3 × E3) => A x.1)
      ((hA.comp contMDiff_fst) x) (p1kvG_smooth (L := L) hf hA hO x)
  exact isOpen_ne_fun (continuous_const.add ((hcenc.comp (hf.continuous.comp continuous_fst)).inner
    (continuous_subtype_val.comp h1))) continuous_const

include hf in
lemma p1kv_wP {W : S × (E3 × E3) → E3} (hW : ContMDiff 𝐈₆ 𝓘(ℝ, E3) ∞ W) :
    ContMDiff 𝐈₆ 𝓘(ℝ, E3) ∞ fun x : S × (E3 × E3) => p1wiP (f x.1 : E3) (W x) := by
  have h : ContMDiff 𝐈₆ 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun x : S × (E3 × E3) => p1wiP (f x.1 : E3) :=
    contDiff_p1wiP.contMDiff.comp
      ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp (hf.comp contMDiff_fst))
  exact h.clm_apply hW

include hf hA in
lemma p1kvN0_smooth (hO : L.O = univ) {Ω : Set (S2 × S2)} {x : S × (E3 × E3)}
    (hx : x ∈ p1kvD f A L Ω) : ContMDiffAt 𝐈₆ 𝓘(ℝ, E3) ∞ (p1kvN0 f A L) x := by
  have hx1 : p1MobInv (A x.1) (p1kvG f A L x.1 x.2.1 x.2.2) ∈ p1NLocImg (f x.1) := hx.1
  have hx2 : ContMDiffAt 𝐈₃ 𝓘(ℝ, E3) ∞ (fun p : S × E3 => p1kvK f A p.1 p.2)
      (x.1, ((p1kvG f A L x.1 x.2.1 x.2.2 : S2) : E3)) := p1kvK_smooth hf hA hx1
  have h1 : ContMDiffAt 𝐈₆ 𝐈₃ ∞ (fun x : S × (E3 × E3) =>
      (x.1, ((p1kvG f A L x.1 x.2.1 x.2.2 : S2) : E3))) x :=
    contMDiffAt_fst.prodMk
      (((contMDiff_coe_sphere (m := ∞) (n := 2)).comp (p1kvG_smooth (L := L) hf hA hO)) x)
  have h2 : ContMDiffAt 𝐈₆ 𝓘(ℝ, E3) ∞ (fun x : S × (E3 × E3) =>
      p1kvK f A x.1 ((p1kvG f A L x.1 x.2.1 x.2.2 : S2) : E3)) x :=
    ContMDiffAt.comp (g := fun p : S × E3 => p1kvK f A p.1 p.2)
      (f := fun x : S × (E3 × E3) => (x.1, ((p1kvG f A L x.1 x.2.1 x.2.2 : S2) : E3))) x hx2 h1
  have h3 : ContMDiffAt 𝐈₆ 𝓘(ℝ, E3) ∞ (fun x : S × (E3 × E3) => p1wiP (f x.1 : E3) x.2.1) x :=
    p1kv_wP hf (contDiff_fst.contMDiff.comp contMDiff_snd) x
  have h4 : ContMDiffAt 𝐈₆ 𝓘(ℝ, E3) ∞ (fun x : S × (E3 × E3) => p1wiP (f x.1 : E3) x.2.2) x :=
    p1kv_wP hf (contDiff_snd.contMDiff.comp contMDiff_snd) x
  unfold p1kvN0
  exact (h2.sub h3).sub h4

include hf hA in
lemma p1kvM0_smooth {J : S2 → S2 → E3} {Ω : Set (S2 × S2)}
    (hJs : ∀ p ∈ Ω, ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞ (fun p : S2 × S2 => J p.1 p.2) p)
    {x : S × (E3 × E3)} (hx : x ∈ p1kvD f A L Ω) :
    ContMDiffAt 𝐈₆ 𝓘(ℝ, E3) ∞ (p1kvM0 f A J) x := by
  have hx1 : (p1kvB f A x.1 x.2.1, p1kvB f A x.1 (x.2.1 + x.2.2)) ∈ Ω := hx.2
  have hx2 : ContMDiffAt 𝐈₃ 𝓘(ℝ, E3 →L[ℝ] E3) ∞ (fun p : S × E3 => fderiv ℝ (p1kvK f A p.1) p.2)
      (x.1, ((p1kvB f A x.1 x.2.1 : S2) : E3)) :=
    p1kv_fib (p1kvK_smooth hf hA (p1kvB_img (f := f) (A := A) x.1 x.2.1))
  have h1 : ContMDiffAt 𝐈₆ 𝐈₃ ∞ (fun x : S × (E3 × E3) =>
      (x.1, ((p1kvB f A x.1 x.2.1 : S2) : E3))) x :=
    contMDiffAt_fst.prodMk (((contMDiff_coe_sphere (m := ∞) (n := 2)).comp (p1kv_B1 hf hA)) x)
  have h2 : ContMDiffAt 𝐈₆ 𝓘(ℝ, E3 →L[ℝ] E3) ∞ (fun x : S × (E3 × E3) =>
      fderiv ℝ (p1kvK f A x.1) ((p1kvB f A x.1 x.2.1 : S2) : E3)) x :=
    ContMDiffAt.comp (g := fun p : S × E3 => fderiv ℝ (p1kvK f A p.1) p.2)
      (f := fun x : S × (E3 × E3) => (x.1, ((p1kvB f A x.1 x.2.1 : S2) : E3))) x hx2 h1
  have h3 : ContMDiffAt 𝐈₆ 𝓘(ℝ, E3) ∞ (fun x : S × (E3 × E3) =>
      J (p1kvB f A x.1 x.2.1) (p1kvB f A x.1 (x.2.1 + x.2.2))) x :=
    ContMDiffAt.comp (g := fun p : S2 × S2 => J p.1 p.2)
      (f := fun x : S × (E3 × E3) => (p1kvB f A x.1 x.2.1, p1kvB f A x.1 (x.2.1 + x.2.2))) x
      (hJs _ hx1) ((p1kv_B1 hf hA x).prodMk (p1kv_B2 hf hA x))
  have h4 : ContMDiffAt 𝐈₆ 𝓘(ℝ, E3) ∞ (fun x : S × (E3 × E3) => p1wiP (f x.1 : E3) x.2.2) x :=
    p1kv_wP hf (contDiff_snd.contMDiff.comp contMDiff_snd) x
  unfold p1kvM0
  exact (h2.clm_apply h3).sub h4

include hf hA in
/-- Both functions vanish where the map is `X(P + V)`. -/
lemma p1kv_NM_zero {J : S2 → S2 → E3}
    (hJ : ∀ (q : S2) (V : E2), J q (L.ex ⟨q, V⟩) = incD q V) {z : S} {P V : E3}
    (h : p1kvG f A L z P V = p1kvB f A z (P + V)) :
    p1kvN0 f A L (z, (P, V)) = 0 ∧ p1kvM0 f A J (z, (P, V)) = 0 := by
  constructor
  · change p1kvK f A z (p1kvG f A L z P V : S2) - p1wiP (f z : E3) P - p1wiP (f z : E3) V = 0
    rw [h, p1kvK_B, p1wi_incD_retrD, map_add]
    abel
  · change fderiv ℝ (p1kvK f A z) ((p1kvB f A z P : S2) : E3)
      (J (p1kvB f A z P) (p1kvB f A z (P + V))) - p1wiP (f z : E3) V = 0
    have e : J (p1kvB f A z P) (p1kvG f A L z P V) = p1kvT f A z P V :=
      (hJ _ _).trans (p1kvT_tan hf hA z P V)
    rw [← h, e, p1kv_ST hf hA, p1wi_incD_retrD, sub_self]

lemma p1kv_retrD_P (q : S2) (w : E3) : retrD q (p1wiP (q : E3) w) = retrD q w := by
  rw [← p1wi_incD_retrD, retrD_incD]

/-- The first relation. -/
lemma p1kv_rel_N {z : S} {p v : E2}
    (h : p1MobInv (A z) (p1kvG f A L z (incD (f z) p) (incD (f z) v)) ∈ p1NLocImg (f z)) :
    L.ex ⟨p1kvB f A z (incD (f z) p), p1kvTh f A z p v⟩ = p1kvB f A z (incD (f z)
      (p + v + retrD (f z) (p1kvN0 f A L (z, (incD (f z) p, incD (f z) v))))) := by
  have e : p + v + retrD (f z) (p1kvN0 f A L (z, (incD (f z) p, incD (f z) v))) =
      retrD (f z) (p1kvK f A z (p1kvG f A L z (incD (f z) p) (incD (f z) v) : S2)) := by
    change p + v + retrD (f z) (_ - p1wiP (f z : E3) (incD (f z) p) -
      p1wiP (f z : E3) (incD (f z) v)) = _
    rw [map_sub, map_sub, p1kv_retrD_P, p1kv_retrD_P, retrD_incD, retrD_incD]
    abel
  rw [e, p1kvB_tan, p1kvB_K h]
  rfl

include hf hA in
/-- The second relation. -/
lemma p1kv_rel_M {J : S2 → S2 → E3} {Ω : Set (S2 × S2)}
    (hJ' : ∀ q y, (q, y) ∈ Ω → incD q (retrD q (J q y)) = J q y ∧ L.ex ⟨q, retrD q (J q y)⟩ = y)
    {z : S} {p v : E2} (h : (p1kvB f A z (incD (f z) p),
      p1kvB f A z (incD (f z) p + incD (f z) v)) ∈ Ω) :
    L.ex ⟨p1kvB f A z (incD (f z) p), p1kvTh f A z p
      (v + retrD (f z) (p1kvM0 f A J (z, (incD (f z) p, incD (f z) v))))⟩ =
        p1kvB f A z (incD (f z) (p + v)) := by
  set u := p1kvB f A z (incD (f z) p) with hu
  set j := J u (p1kvB f A z (incD (f z) p + incD (f z) v)) with hj
  obtain ⟨j1, j2⟩ := hJ' _ _ h
  have e : v + retrD (f z) (p1kvM0 f A J (z, (incD (f z) p, incD (f z) v))) =
      retrD (f z) (fderiv ℝ (p1kvK f A z) (u : E3) j) := by
    change v + retrD (f z) (fderiv ℝ (p1kvK f A z) (u : E3) j - p1wiP (f z : E3) (incD (f z) v)) = _
    rw [map_sub, p1kv_retrD_P, retrD_incD]
    abel
  have e2 : p1kvTh f A z p (retrD (f z) (fderiv ℝ (p1kvK f A z) (u : E3) j)) = retrD u j := by
    have h1 := p1kvTh_incD hf hA z p (retrD (f z) (fderiv ℝ (p1kvK f A z) (u : E3) j))
    rw [p1kvT_proj hf hA] at h1
    have h2 := p1kv_TS hf hA z p (retrD u j)
    rw [← hu, show incD u (retrD u j) = j from j1] at h2
    rw [h2] at h1
    exact (retrD_incD u _).symm.trans (congrArg (retrD u) h1)
  refine (congrArg (fun w : E2 => L.ex ⟨u, p1kvTh f A z p w⟩) e).trans ?_
  refine (congrArg (fun w : E2 => L.ex ⟨u, w⟩) e2).trans ?_
  rw [map_add]
  exact j2

/-! ## The result -/

include hf hA in
/-- **The coordinate change, uniformly in the centre.** -/
theorem p1kv_geo (hL : P1kvInvd L) (F : Finset S) {y : S → E2}
    (hy : Continuous fun z => incD (f z) (y z))
    (hF : ∀ z₀ ∈ F, f z₀ = pt 2 ∧ ∃ c₀, (∀ᶠ z in 𝓝 z₀, A z = c₀) ∧
      P1kjAff L (p1kvPsi (p1hdInv c₀)
        (φ₂ (p1Mob (p1hdInv c₀) (p1kvB f A z₀ (incD (f z₀) (y z₀))))))) :
    ∃ n m : S × (E3 × E3) → E3, ContMDiff 𝐈₆ 𝓘(ℝ, E3) ∞ n ∧ ContMDiff 𝐈₆ 𝓘(ℝ, E3) ∞ m ∧
      (∀ z₀ ∈ F, ∀ᶠ z in 𝓝 z₀, ∀ w, n (z, w) = 0 ∧ m (z, w) = 0) ∧
      (∀ z, n (z, (0, 0)) = 0 ∧ m (z, (0, 0)) = 0) ∧
      ∃ ρ > 0, ∀ z (p v : E2), ‖incD (f z) p - incD (f z) (y z)‖ < ρ → ‖incD (f z) v‖ < ρ →
        L.ex ⟨p1kvB f A z (incD (f z) p), p1kvTh f A z p v⟩ = p1kvB f A z (incD (f z)
          (p + v + retrD (f z) (n (z, (incD (f z) p, incD (f z) v))))) ∧
        L.ex ⟨p1kvB f A z (incD (f z) p), p1kvTh f A z p
          (v + retrD (f z) (m (z, (incD (f z) p, incD (f z) v))))⟩ =
            p1kvB f A z (incD (f z) (p + v)) := by
  classical
  obtain ⟨hO, J, Ω, hΩ, hΩd, hJ, hJ', hJs⟩ := hL
  have hG0 : ∀ z P, p1kvG f A L z P 0 = p1kvB f A z (P + 0) := fun z P => by
    rw [p1kvG_zero, add_zero]
  set Y : S → E3 := fun z => incD (f z) (y z) with hY
  have hW : ∀ z₀ ∈ F, ∃ (W : Set (S × (E3 × E3))) (C : Set S), IsOpen W ∧ IsClosed C ∧ C ∈ 𝓝 z₀ ∧
      (∀ z ∈ C, (z, (Y z, 0)) ∈ W) ∧
      ∀ x ∈ W, p1kvG f A L x.1 x.2.1 x.2.2 = p1kvB f A x.1 (x.2.1 + x.2.2) := fun z₀ hz₀ => by
    obtain ⟨h1, c₀, h2, h3⟩ := hF z₀ hz₀
    obtain ⟨-, -, h4⟩ := p1kv_near_node ⟨hf, hA⟩ h1 h2 h3
    obtain ⟨W, hWs, hWo, hWz⟩ := mem_nhds_iff.1 h4
    have hc : Continuous fun z => (z, (Y z, (0 : E3))) :=
      continuous_id.prodMk (hy.prodMk continuous_const)
    obtain ⟨C, hC, hCc, hCW⟩ := exists_mem_nhds_isClosed_subset
      (hc.continuousAt.preimage_mem_nhds (x := z₀) (hWo.mem_nhds hWz))
    exact ⟨W, C, hWo, hCc, hC, fun z hz => hCW hz, fun x hx => hWs hx⟩
  choose! W C hWo hCc hCn hCW hWG using hW
  set U : Set (S × (E3 × E3)) := p1kvD f A L Ω ∩ ⋂ z₀ ∈ F, (W z₀ ∪ {x | x.1 ∉ C z₀}) with hU
  have hUo : IsOpen U := (isOpen_p1kvD hf hA hO hΩ).inter
    (isOpen_biInter_finset fun z₀ hz₀ =>
      (hWo z₀ hz₀).union ((hCc z₀ hz₀).isOpen_compl.preimage continuous_fst))
  have hYU : ∀ z, (z, (Y z, 0)) ∈ U := fun z => by
    refine ⟨⟨?_, ?_⟩, mem_iInter₂.2 fun z₀ hz₀ => ?_⟩
    · change p1MobInv (A z) (p1kvG f A L z (Y z) 0) ∈ p1NLocImg (f z)
      rw [p1kvG_zero]; exact p1kvB_img z _
    · change (p1kvB f A z (Y z), p1kvB f A z (Y z + 0)) ∈ Ω
      rw [add_zero]; exact hΩd _
    · by_cases h : z ∈ C z₀
      · exact Or.inl (hCW z₀ hz₀ z h)
      · exact Or.inr h
  obtain ⟨κ, hκ, hκ0, ρ, hρ, hκ1⟩ := p1kv_cut hy hUo hYU
  have hcut : ∀ {g : S × (E3 × E3) → E3}, (∀ x ∈ p1kvD f A L Ω, ContMDiffAt 𝐈₆ 𝓘(ℝ, E3) ∞ g x) →
      ContMDiff 𝐈₆ 𝓘(ℝ, E3) ∞ fun x => κ x • g x := fun {g} hg x => by
    by_cases hx : x ∈ U
    · exact (hκ x).smul (hg x hx.1)
    · refine (contMDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq ?_
      filter_upwards [hκ0 x hx] with x' hx'
      rw [hx', zero_smul]
  have hzc : ∀ z P V, p1kvG f A L z P V = p1kvB f A z (P + V) ∨ κ (z, (P, V)) = 0 →
      κ (z, (P, V)) • p1kvN0 f A L (z, (P, V)) = 0 ∧
        κ (z, (P, V)) • p1kvM0 f A J (z, (P, V)) = 0 := by
    rintro z P V (h | h)
    · obtain ⟨h1, h2⟩ := p1kv_NM_zero hf hA hJ h
      rw [h1, h2, smul_zero]; exact ⟨rfl, rfl⟩
    · rw [h, zero_smul, zero_smul]; exact ⟨rfl, rfl⟩
  refine ⟨fun x => κ x • p1kvN0 f A L x, fun x => κ x • p1kvM0 f A J x,
    hcut fun x hx => p1kvN0_smooth hf hA hO hx, hcut fun x hx => p1kvM0_smooth hf hA hJs hx,
    fun z₀ hz₀ => ?_, fun z => hzc z 0 0 (Or.inl (hG0 z 0)), ρ, hρ, fun z p v hp hv => ?_⟩
  · filter_upwards [hCn z₀ hz₀] with z hz w
    refine hzc z w.1 w.2 ?_
    by_cases hx : (z, (w.1, w.2)) ∈ U
    · have h1 : (z, (w.1, w.2)) ∈ W z₀ ∪ {x | x.1 ∉ C z₀} := mem_iInter₂.1 hx.2 z₀ hz₀
      have h2 : (z, (w.1, w.2)) ∈ W z₀ := h1.resolve_right fun h => h hz
      have h3 : p1kvG f A L z w.1 w.2 = p1kvB f A z (w.1 + w.2) :=
        hWG z₀ hz₀ (z, (w.1, w.2)) h2
      exact Or.inl h3
    · exact Or.inr (hκ0 _ hx).self_of_nhds
  · obtain ⟨k1, k2⟩ := hκ1 z _ _ hp hv
    have k3 : p1MobInv (A z) (p1kvG f A L z (incD (f z) p) (incD (f z) v)) ∈ p1NLocImg (f z) :=
      k2.1.1
    have k4 : (p1kvB f A z (incD (f z) p), p1kvB f A z (incD (f z) p + incD (f z) v)) ∈ Ω :=
      k2.1.2
    have e1 : κ (z, (incD (f z) p, incD (f z) v)) •
        p1kvN0 f A L (z, (incD (f z) p, incD (f z) v)) =
          p1kvN0 f A L (z, (incD (f z) p, incD (f z) v)) := by rw [k1, one_smul]
    have e2 : κ (z, (incD (f z) p, incD (f z) v)) •
        p1kvM0 f A J (z, (incD (f z) p, incD (f z) v)) =
          p1kvM0 f A J (z, (incD (f z) p, incD (f z) v)) := by rw [k1, one_smul]
    exact ⟨(p1kv_rel_N k3).trans (congrArg (fun w : E3 => p1kvB f A z (incD (f z)
      (p + v + retrD (f z) w))) e1.symm), (congrArg (fun w : E3 => L.ex ⟨p1kvB f A z (incD (f z) p),
        p1kvTh f A z p (v + retrD (f z) w)⟩) e2).trans (p1kv_rel_M hf hA hJ' k4)⟩

include hf hA in
/-- `v ↦ exp_{X(p)}(Θ_p v)` is injective. -/
theorem p1kv_ex_inj (hL : P1kvInvd L) {z : S} {p v w : E2}
    (h : L.ex ⟨p1kvB f A z (incD (f z) p), p1kvTh f A z p v⟩ =
      L.ex ⟨p1kvB f A z (incD (f z) p), p1kvTh f A z p w⟩) : v = w := by
  obtain ⟨-, J, Ω, -, -, hJ, -, -⟩ := hL
  have h1 := congrArg (J (p1kvB f A z (incD (f z) p))) h
  rw [hJ, hJ] at h1
  have h2 := congrArg (retrD (p1kvB f A z (incD (f z) p))) h1
  rw [retrD_incD, retrD_incD] at h2
  exact p1kvTh_inj hf hA z p h2

lemma p1kvB_inj' {z : S} {p q : E2}
    (h : p1kvB f A z (incD (f z) p) = p1kvB f A z (incD (f z) q)) : p = q := by
  have h1 := congrArg (retrD (f z)) (p1kvB_inj h)
  simpa only [retrD_incD] using h1

end Geo

end GWMemoir
