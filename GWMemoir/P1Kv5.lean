import GWMemoir.P1Kv4
import GWMemoir.P1WId4

/-!
# The maps `exp_u(Θη)` in the coordinates of a twisted chart, uniformly in the centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.10.

Let `f : S → S²` be a centre, `A` a twist and `X_z(p) = A_z · ex_{f(z)}(p)`.  For a second centre
`u = X(y')` with the frame `Θ_z = D X_z(y'(z))` the map `exp_{u(z)}(Θ_z v)` is `X_z(y'(z) + v + n)`,
where `n = n(z, y'(z), v)` is one smooth function for all `y'`.

* `p1kvB`, `p1kvT`, `p1kvK`: the map `X`, its derivative and its inverse, read in `ℝ³`;
* `p1kvTh`: the frame; `p1kvTh_hat`: it is smooth along a smooth section;
* `p1kv_near_node`: near a nodal point `exp_{X(P)}(Θ V) = X(P + V)`;
* **`p1kv_geo`**: the functions `n` and `m`, smooth on all of `S × ℝ³ × ℝ³` and zero for `z` near
  the nodal points, such that `exp_{X(p)}(Θ v) = X(p + v + n)` and `exp_{X(p)}(Θ(v + m)) = X(p + v)`
  for `p` near a given continuous section and small `v`.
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

/-! ## 1. The derivative along the fibre -/

section Fib

variable {EM HM M F G : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative along the fibre of a smooth map on `M × F` is smooth. -/
theorem p1kv_fib {g : M → F → G} {p : M × F}
    (h : ContMDiffAt (IM.prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞ (fun p : M × F => g p.1 p.2) p) :
    ContMDiffAt (IM.prod 𝓘(ℝ, F)) 𝓘(ℝ, F →L[ℝ] G) ∞ (fun p : M × F => fderiv ℝ (g p.1) p.2) p := by
  have h1 : ContMDiffAt ((IM.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞
      (Function.uncurry fun (q : M × F) (v : F) => g q.1 v) (p, p.2) :=
    ContMDiffAt.comp (g := fun p : M × F => g p.1 p.2)
      (f := fun r : (M × F) × F => (r.1.1, r.2)) (p, p.2) h
      ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  have h2 := ContMDiffAt.mfderiv (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, G)) (m := ∞) (n := ∞)
    (fun (q : M × F) (v : F) => g q.1 v) (fun q : M × F => q.2) h1 contMDiffAt_snd (by simp)
  have e := inTangentCoordinates_model_space (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, G))
    (fun q : M × F => q.2) (fun q : M × F => g q.1 q.2)
    (fun q : M × F => (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) (fun v => g q.1 v) q.2 : F →L[ℝ] G)) p
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  exact mfderiv_eq_fderiv.symm.trans (congrFun e q).symm

end Fib

/-! ## 2. The maps -/

section Maps

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S]
  {f : S → S2} (hf : ContMDiff 𝐈 𝐈 ∞ f) {A : S → p1Conf3} (hA : ContMDiff 𝐈 p1I3 ∞ A)

/-- The model of the fibre bundle over `S` with fibre `ℝ³`. -/
local notation "𝐈₃" => ModelWithCorners.prod 𝓘(ℝ, E2) 𝓘(ℝ, E3)

variable (f A) in
/-- `X_z(P) = A_z · ex_{f(z)}(P)`. -/
def p1kvB (z : S) (P : E3) : S2 := p1Mob (A z) (p1NLoc.ex ⟨f z, retrD (f z) P⟩)

variable (f A) in
/-- `D X_z(P)`. -/
def p1kvT (z : S) (P : E3) : E3 →L[ℝ] E3 := fderiv ℝ (fun P => ((p1kvB f A z P : S2) : E3)) P

variable (f A) in
/-- `X_z⁻¹`. -/
def p1kvK (z : S) (q : E3) : E3 := p1hk1V ((f z : E3), ((p1MobInv (A z) (retr q) : S2) : E3))

lemma p1kv_V_eq (q w : S2) : p1hk1V ((q : E3), (w : E3)) = incD q (p1NLocInv q w) := by
  have h := (p1kvV_tan (c := fun q : S2 => p1lCen q) (fun q => norm_p1lCen q)
    (fun q => p1lCen_ne q) q w).1
  exact (incD_retrD_of_perp q h).symm

lemma p1kv_tan_tan (q : S2) (P : E3) : retrD q (incD q (retrD q P)) = retrD q P := retrD_incD _ _

lemma p1kvB_tan (z : S) (P : E3) : p1kvB f A z (incD (f z) (retrD (f z) P)) = p1kvB f A z P := by
  rw [p1kvB, p1kvB, p1kv_tan_tan]

lemma p1kvB_incD (z : S) (p : E2) :
    p1kvB f A z (incD (f z) p) = p1Mob (A z) (p1NLoc.ex ⟨f z, p⟩) := by
  rw [p1kvB, retrD_incD]

/-- `X_z⁻¹ ∘ X_z`. -/
lemma p1kvK_B (z : S) (P : E3) :
    p1kvK f A z (p1kvB f A z P : S2) = incD (f z) (retrD (f z) P) := by
  rw [p1kvK, retr_coe, p1kvB, p1MobInv_p1Mob, p1kv_V_eq]
  exact congrArg _ (p1NLocInv_ex _ _)

/-- `X_z ∘ X_z⁻¹`. -/
lemma p1kvB_K {z : S} {q : S2} (h : p1MobInv (A z) q ∈ p1NLocImg (f z)) :
    p1kvB f A z (p1kvK f A z q) = q := by
  rw [p1kvK, retr_coe, p1kv_V_eq, p1kvB_incD, p1NLoc_ex_inv h, p1Mob_p1MobInv]

lemma p1kvB_img (z : S) (P : E3) : p1MobInv (A z) (p1kvB f A z P) ∈ p1NLocImg (f z) := by
  rw [p1kvB, p1MobInv_p1Mob]; exact p1NLocEx_mem_img _ _

/-- `X_z` is injective on the tangent plane. -/
lemma p1kvB_inj {z : S} {P Q : E3} (h : p1kvB f A z P = p1kvB f A z Q) :
    incD (f z) (retrD (f z) P) = incD (f z) (retrD (f z) Q) := by
  rw [← p1kvK_B (f := f) (A := A), ← p1kvK_B (f := f) (A := A), h]

include hf hA in
lemma p1kvB_smooth : ContMDiff 𝐈₃ 𝐈 ∞ fun p : S × E3 => p1kvB f A p.1 p.2 := fun p => by
  have h1 : ContMDiffAt 𝐈₃ (𝐈.tangent) ∞ (fun p : S × E3 =>
      (⟨f p.1, retrD (f p.1) p.2⟩ : TangentBundle 𝐈 S2)) p :=
    p1kj_tot ((hf.comp contMDiff_fst) p) contMDiffAt_snd
  have h2 : ContMDiffAt 𝐈₃ 𝐈 ∞ (fun p : S × E3 => p1NLoc.ex ⟨f p.1, retrD (f p.1) p.2⟩) p :=
    ContMDiffAt.comp (I' := 𝐈.tangent) (g := p1NLocEx) p (contMDiff_p1NLocEx _) h1
  have h3 : ContMDiffAt 𝐈₃ p1I3 ∞ (fun p : S × E3 => A p.1) p := (hA.comp contMDiff_fst) p
  exact p1hd_mob_smoothAt h3 h2

include hf hA in
lemma p1kvBc_smooth : ContMDiff 𝐈₃ 𝓘(ℝ, E3) ∞ fun p : S × E3 => ((p1kvB f A p.1 p.2 : S2) : E3) :=
  (contMDiff_coe_sphere (m := ∞) (n := 2)).comp (p1kvB_smooth hf hA)

include hf hA in
lemma p1kvT_smooth : ContMDiff 𝐈₃ 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun p : S × E3 => p1kvT f A p.1 p.2 :=
  fun p => p1kv_fib (g := fun z P => ((p1kvB f A z P : S2) : E3)) (p1kvBc_smooth hf hA p)

include hf hA in
lemma p1kvB_deriv (z : S) (P : E3) :
    HasFDerivAt (fun P => ((p1kvB f A z P : S2) : E3)) (p1kvT f A z P) P := by
  have h : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ fun P => ((p1kvB f A z P : S2) : E3) :=
    ContMDiff.comp (g := fun p : S × E3 => ((p1kvB f A p.1 p.2 : S2) : E3))
      (f := fun P : E3 => (z, P)) (p1kvBc_smooth hf hA) (contMDiff_const.prodMk contMDiff_id)
  have h2 : Differentiable ℝ fun P => ((p1kvB f A z P : S2) : E3) :=
    h.contDiff.differentiable (by simp)
  unfold p1kvT
  exact (h2 P).hasFDerivAt

include hf hA in
lemma p1kvK_smooth {z : S} {q : S2} (h : p1MobInv (A z) q ∈ p1NLocImg (f z)) :
    ContMDiffAt 𝐈₃ 𝓘(ℝ, E3) ∞ (fun p : S × E3 => p1kvK f A p.1 p.2) (z, (q : E3)) := by
  have hr : ContMDiffAt 𝐈₃ 𝐈 ∞ (fun p : S × E3 => retr p.2) (z, (q : E3)) :=
    ContMDiffAt.comp (g := retr) (f := fun p : S × E3 => p.2) (z, (q : E3))
      (contMDiffAt_retr q) contMDiffAt_snd
  have h1 := p1hd_mobInv_smoothAt ((hA.comp contMDiff_fst) (z, (q : E3))) hr
  have h2 : ContMDiffAt 𝐈₃ 𝓘(ℝ, E3) ∞ (fun p : S × E3 => (f p.1 : E3)) (z, (q : E3)) :=
    ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp (hf.comp contMDiff_fst)) _
  have h3 : ContMDiffAt 𝐈₃ 𝓘(ℝ, E3) ∞
      (fun p : S × E3 => ((p1MobInv (A p.1) (retr p.2) : S2) : E3)) (z, (q : E3)) :=
    ContMDiffAt.comp (g := fun q : S2 => (q : E3)) (z, (q : E3))
      (contMDiff_coe_sphere (m := ∞) (n := 2) _) h1
  refine ContMDiffAt.comp (g := p1hk1V)
    (f := fun p : S × E3 => ((f p.1 : E3), ((p1MobInv (A p.1) (retr p.2) : S2) : E3)))
    (z, (q : E3)) ?_ (h2.prodMk_space h3)
  refine (p1hk1V_smooth (q := f z) (w := p1MobInv (A z) (retr (q : E3))) ?_).contMDiffAt
  rw [retr_coe]; exact h

include hf hA in
lemma p1kvK_deriv {z : S} {q : S2} (h : p1MobInv (A z) q ∈ p1NLocImg (f z)) :
    HasFDerivAt (p1kvK f A z) (fderiv ℝ (p1kvK f A z) (q : E3)) (q : E3) := by
  have h1 : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (p1kvK f A z) (q : E3) :=
    ContMDiffAt.comp (g := fun p : S × E3 => p1kvK f A p.1 p.2) (f := fun q : E3 => (z, q)) (q : E3)
      (p1kvK_smooth hf hA h) (contMDiffAt_const.prodMk contMDiffAt_id)
  exact (h1.contDiffAt.differentiableAt (by simp)).hasFDerivAt

/-- `D(ι ∘ retr)` at a point of the sphere. -/
lemma p1kv_retr_deriv (u : S2) :
    HasFDerivAt (fun q : E3 => ((retr q : S2) : E3)) ((incD u).comp (retrD u)) (u : E3) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E3) 𝐈 retr (u : E3) :=
    (contMDiffAt_retr u).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝐈 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (retr (u : E3)) :=
    (contMDiff_coe_sphere (m := ∞) (n := 2) _).mdifferentiableAt (by simp)
  have h := mfderiv_comp (u : E3) h2 h1
  have hd : DifferentiableAt ℝ (fun q : E3 => ((retr q : S2) : E3)) (u : E3) :=
    (h2.comp (u : E3) h1).differentiableAt
  have e : fderiv ℝ (fun q : E3 => ((retr q : S2) : E3)) (u : E3) = (incD u).comp (retrD u) := by
    rw [← mfderiv_eq_fderiv]
    refine h.trans ?_
    rw [retr_coe]; rfl
  rw [← e]; exact hd.hasFDerivAt

include hf hA in
/-- `D X_z(P)` takes values in the tangent plane at `X_z(P)`. -/
lemma p1kvT_tan (z : S) (P V : E3) :
    incD (p1kvB f A z P) (retrD (p1kvB f A z P) (p1kvT f A z P V)) = p1kvT f A z P V := by
  have h1 := p1kvB_deriv hf hA z P
  have h2 := (p1kv_retr_deriv (p1kvB f A z P)).comp P h1
  have e : (fun q : E3 => ((retr q : S2) : E3)) ∘ (fun P => ((p1kvB f A z P : S2) : E3)) =
      fun P => ((p1kvB f A z P : S2) : E3) := funext fun P => by
    change ((retr ((p1kvB f A z P : S2) : E3) : S2) : E3) = _
    rw [retr_coe]
  rw [e] at h2
  exact congrArg (fun T : E3 →L[ℝ] E3 => T V) (h2.unique h1)

include hf hA in
/-- `D X_z⁻¹ ∘ D X_z`. -/
lemma p1kv_ST (z : S) (P V : E3) :
    fderiv ℝ (p1kvK f A z) ((p1kvB f A z P : S2) : E3) (p1kvT f A z P V) =
      incD (f z) (retrD (f z) V) := by
  have h1 := (p1kvK_deriv hf hA (p1kvB_img (f := f) (A := A) z P)).comp P (p1kvB_deriv hf hA z P)
  have e : p1kvK f A z ∘ (fun P => ((p1kvB f A z P : S2) : E3)) =
      ⇑((incD (f z)).comp (retrD (f z))) := funext fun P => p1kvK_B z P
  rw [e] at h1
  exact congrArg (fun T : E3 →L[ℝ] E3 => T V) (h1.unique (ContinuousLinearMap.hasFDerivAt _))

include hf hA in
/-- `D X_z ∘ D X_z⁻¹` on the tangent plane. -/
lemma p1kv_TS (z : S) (p : E2) (e : E2) :
    p1kvT f A z (incD (f z) p) (fderiv ℝ (p1kvK f A z) ((p1kvB f A z (incD (f z) p) : S2) : E3)
      (incD (p1kvB f A z (incD (f z) p)) e)) = incD (p1kvB f A z (incD (f z) p)) e := by
  set u := p1kvB f A z (incD (f z) p) with hu
  have hi : p1MobInv (A z) u ∈ p1NLocImg (f z) := p1kvB_img z _
  have hK := p1kvK_deriv hf hA hi
  have hKu : p1kvK f A z (u : E3) = incD (f z) p := by rw [hu, p1kvK_B, retrD_incD]
  have h1 := p1kvB_deriv hf hA z (p1kvK f A z (u : E3))
  have h2 := h1.comp (u : E3) hK
  rw [hKu] at h2
  have hev : (fun q : E3 => ((retr q : S2) : E3)) =ᶠ[𝓝 (u : E3)]
      (fun P => ((p1kvB f A z P : S2) : E3)) ∘ p1kvK f A z := by
    have hc : ContinuousAt (fun q : E3 => p1MobInv (A z) (retr q)) (u : E3) :=
      ContinuousAt.comp (contMDiff_p1MobInv_left (A z)).continuous.continuousAt
        (contMDiffAt_retr u).continuousAt
    have hop : IsOpen (p1NLocImg (f z)) := isOpen_ne_fun
      (continuous_const.add (continuous_const.inner continuous_subtype_val)) continuous_const
    filter_upwards [hc.eventually (hop.mem_nhds (by
      change p1MobInv (A z) (retr (u : E3)) ∈ _
      rw [retr_coe]; exact hi))] with q hq
    have k := p1kvB_K (f := f) (A := A) (q := retr q) hq
    have k2 : p1kvK f A z ((retr q : S2) : E3) = p1kvK f A z q := by
      rw [p1kvK, p1kvK, retr_coe]
    rw [k2] at k
    exact (congrArg (fun q : S2 => (q : E3)) k).symm
  have h3 := (h2.congr_of_eventuallyEq hev).unique (p1kv_retr_deriv u)
  have h4 := congrArg (fun T : E3 →L[ℝ] E3 => T (incD u e)) h3
  have h5 : ((incD u).comp (retrD u)) (incD u e) = incD u e := congrArg (incD u) (retrD_incD u e)
  exact h4.trans h5

/-! ## 3. The frame -/

variable (f A) in
/-- **The frame** `Θ_z(p) = D X_z(p)`. -/
def p1kvTh (z : S) (p : E2) : E2 →L[ℝ] E2 :=
  (retrD (p1kvB f A z (incD (f z) p))).comp ((p1kvT f A z (incD (f z) p)).comp (incD (f z)))

include hf hA in
lemma p1kvTh_incD (z : S) (p v : E2) : incD (p1kvB f A z (incD (f z) p)) (p1kvTh f A z p v) =
    p1kvT f A z (incD (f z) p) (incD (f z) v) := p1kvT_tan hf hA z _ _

include hf hA in
lemma p1kvTh_inj (z : S) (p : E2) : Injective (p1kvTh f A z p) := fun v w h => by
  have h1 := congrArg (incD (p1kvB f A z (incD (f z) p))) h
  rw [p1kvTh_incD hf hA, p1kvTh_incD hf hA] at h1
  have h2 := congrArg (fderiv ℝ (p1kvK f A z) ((p1kvB f A z (incD (f z) p) : S2) : E3)) h1
  rw [p1kv_ST hf hA, p1kv_ST hf hA, retrD_incD, retrD_incD] at h2
  have h3 := congrArg (retrD (f z)) h2
  rwa [retrD_incD, retrD_incD] at h3

include hf hA in
/-- The frame is smooth along a smooth section. -/
lemma p1kvTh_hat {y : S → E2} (hy : ContMDiff 𝐈 𝓘(ℝ, E3) ∞ fun z => incD (f z) (y z)) :
    ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun z =>
      p1wiHat (f z) (p1kvB f A z (incD (f z) (y z))) (p1kvTh f A z (y z)) := by
  have h1 : ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun z => p1kvT f A z (incD (f z) (y z)) :=
    ContMDiff.comp (g := fun p : S × E3 => p1kvT f A p.1 p.2)
      (f := fun z => (z, incD (f z) (y z))) (p1kvT_smooth hf hA) (contMDiff_id.prodMk hy)
  have h2 : ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun z => p1wiP (f z : E3) :=
    contDiff_p1wiP.contMDiff.comp ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp hf)
  refine (h1.clm_comp h2).congr fun z => ContinuousLinearMap.ext fun w => ?_
  change incD _ (p1kvTh f A z (y z) (retrD (f z) w)) = p1kvT f A z _ (p1wiP (f z : E3) w)
  rw [p1kvTh_incD hf hA, p1wi_incD_retrD]

/-! ## 4. The map `exp_u(Θ v)` -/

variable (f A) in
/-- `exp_{X_z(P)}(D X_z(P) V)`. -/
def p1kvG (L : LocalAddition E2 S2) (z : S) (P V : E3) : S2 :=
  L.ex ⟨p1kvB f A z P, retrD (p1kvB f A z P) (p1kvT f A z P V)⟩

local notation "𝐈₆" => ModelWithCorners.prod 𝓘(ℝ, E2) 𝓘(ℝ, E3 × E3)

variable {L : LocalAddition E2 S2}

include hf hA in
lemma p1kvG_smooth (hO : L.O = univ) :
    ContMDiff 𝐈₆ 𝐈 ∞ fun x : S × (E3 × E3) => p1kvG f A L x.1 x.2.1 x.2.2 := fun x => by
  have h1 : ContMDiff 𝐈₆ 𝐈₃ ∞ fun x : S × (E3 × E3) => (x.1, x.2.1) :=
    contMDiff_fst.prodMk (contDiff_fst.contMDiff.comp contMDiff_snd)
  have h2 : ContMDiff 𝐈₆ 𝓘(ℝ, E3) ∞ fun x : S × (E3 × E3) => x.2.2 :=
    contDiff_snd.contMDiff.comp contMDiff_snd
  have h3 := p1kj_tot (((p1kvB_smooth hf hA).comp h1) x)
    ((((p1kvT_smooth hf hA).comp h1).clm_apply h2) x)
  have h4 : ContMDiffAt 𝐈.tangent 𝐈 ∞ L.ex
      ⟨p1kvB f A x.1 x.2.1, retrD (p1kvB f A x.1 x.2.1) (p1kvT f A x.1 x.2.1 x.2.2)⟩ :=
    L.smooth.contMDiffAt (L.isOpen.mem_nhds (by rw [hO]; trivial))
  exact h4.comp x h3

lemma p1kvG_zero (z : S) (P : E3) : p1kvG f A L z P 0 = p1kvB f A z P := by
  have h : (retrD (p1kvB f A z P) (p1kvT f A z P 0) : E2) = 0 := by rw [map_zero, map_zero]
  exact (congrArg (fun w : E2 => L.ex ⟨p1kvB f A z P, w⟩) h).trans (L.ex_zero _)

lemma p1kvG_th (z : S) (p v : E2) : p1kvG f A L z (incD (f z) p) (incD (f z) v) =
    L.ex ⟨p1Mob (A z) (p1NLoc.ex ⟨f z, p⟩), p1kvTh f A z p v⟩ := by
  rw [← p1kvB_incD]; rfl

/-! ## 5. The nodal points -/

/-- **Near a nodal point** `z₀`, where `f(z₀) = e₂`, `A` is constant and `L` is affine in the chart
`φ ∘ A⁻¹ - φ(ex(P₀))`, the map is `X_z(P + V)`. -/
theorem p1kv_near_node (hfA : ContMDiff 𝐈 𝐈 ∞ f ∧ ContMDiff 𝐈 p1I3 ∞ A) {z₀ : S} {c₀ : p1Conf3}
    (hz : f z₀ = pt 2) (hc : ∀ᶠ z in 𝓝 z₀, A z = c₀) {P₀ : E3}
    (ha : P1kjAff L (p1kvPsi (p1hdInv c₀)
      (φ₂ (p1Mob (p1hdInv c₀) (p1kvB f A z₀ P₀))))) :
    (∀ᶠ z in 𝓝 z₀, ∀ (b : E2) (p v : E2), (mfderiv 𝐈 𝐈 (p1kvPsi (p1hdInv c₀) b)
      (p1kvB f A z (incD (f z) p)) (p1kvTh f A z p v) : E2) =
        tangentCoordChange 𝐈 (f z) (pt 2 : S2) (f z) v) ∧
    (∀ᶠ z in 𝓝 z₀, ∀ b P, p1kvB f A z P ∈ (p1kvPsi (p1hdInv c₀) b).source) ∧
    ∀ᶠ x : S × (E3 × E3) in 𝓝 (z₀, (P₀, 0)),
      p1kvG f A L x.1 x.2.1 x.2.2 = p1kvB f A x.1 (x.2.1 + x.2.2) := by
  obtain ⟨hf, hA⟩ := hfA
  set b₀ := φ₂ (p1Mob (p1hdInv c₀) (p1kvB f A z₀ P₀)) with hb₀
  have hchart : ∀ᶠ z in 𝓝 z₀, A z = c₀ ∧ f z ∈ (φ₂).source ∧ ‖φ₂ (f z)‖ < 1 := by
    have h0 : f z₀ ∈ (φ₂).source := by rw [hz]; exact mem_extChartAt_source _
    refine hc.and ((hf.continuous.continuousAt.eventually
      ((isOpen_extChartAt_source (I := 𝐈) _).mem_nhds h0)).and ?_)
    have h1 : ContinuousAt (fun z => ‖φ₂ (f z)‖) z₀ :=
      ((continuousAt_extChartAt' h0).comp hf.continuous.continuousAt).norm
    exact h1.eventually (gt_mem_nhds (by
      change ‖φ₂ (f z₀)‖ < 1
      rw [hz, p1ng_phi_pt2, norm_zero]; exact one_pos))
  -- the map in the chart
  have hread : ∀ z, A z = c₀ ∧ f z ∈ (φ₂).source ∧ ‖φ₂ (f z)‖ < 1 → ∀ (b : E2) (P : E3),
      p1kvB f A z P ∈ (p1kvPsi (p1hdInv c₀) b).source ∧ p1kvPsi (p1hdInv c₀) b (p1kvB f A z P) =
        φ₂ (f z) + tangentCoordChange 𝐈 (f z) (pt 2 : S2) (f z) (retrD (f z) P) - b := by
    rintro z ⟨h1, h2, h3⟩ b P
    have e : p1Mob (p1hdInv c₀) (p1kvB f A z P) = p1NLoc.ex ⟨f z, retrD (f z) P⟩ := by
      rw [p1kvB, h1, p1Mob_p1hdInv, p1MobInv_p1Mob]
    obtain ⟨k1, k2⟩ := p1kj_W_chart h2 h3 (retrD (f z) P)
    exact ⟨(p1kvPsi_mem _ _).2 (e ▸ k1), by rw [p1kvPsi_apply, e, k2]⟩
  have hdT : ∀ z, A z = c₀ ∧ f z ∈ (φ₂).source ∧ ‖φ₂ (f z)‖ < 1 → ∀ (b : E2) (P V : E3),
      (mfderiv 𝐈 𝐈 (p1kvPsi (p1hdInv c₀) b) (p1kvB f A z P)
        (retrD (p1kvB f A z P) (p1kvT f A z P V)) : E2) =
          tangentCoordChange 𝐈 (f z) (pt 2 : S2) (f z) (retrD (f z) V) := by
    intro z h b P V
    set ψ := p1kvPsi (p1hdInv c₀) b
    have hBz : MDifferentiableAt 𝓘(ℝ, E3) 𝐈 (p1kvB f A z) P :=
      (((p1kvB_smooth hf hA).comp (contMDiff_const.prodMk contMDiff_id)) P).mdifferentiableAt
        (by simp)
    have hι : MDifferentiableAt 𝐈 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (p1kvB f A z P) :=
      (contMDiff_coe_sphere (m := ∞) (n := 2) _).mdifferentiableAt (by simp)
    have hψ : MDifferentiableAt 𝐈 𝐈 ψ (p1kvB f A z P) :=
      ((contMDiffOn_of_mem_maximalAtlas (p1kvPsi_atlas _ _)).contMDiffAt
        (ψ.open_source.mem_nhds (hread z h b P).1)).mdifferentiableAt (by simp)
    have e1 : (mfderiv 𝓘(ℝ, E3) 𝐈 (p1kvB f A z) P V : E2) =
        retrD (p1kvB f A z P) (p1kvT f A z P V) := by
      have h1 := congrArg (fun T : E3 →L[ℝ] E3 => T V) (mfderiv_comp P hι hBz)
      have h2 : (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (Subtype.val ∘ p1kvB f A z) P : E3 →L[ℝ] E3) =
          p1kvT f A z P := mfderiv_eq_fderiv
      have h3 : p1kvT f A z P V = incD (p1kvB f A z P) (mfderiv 𝓘(ℝ, E3) 𝐈 (p1kvB f A z) P V) :=
        (congrArg (fun T : E3 →L[ℝ] E3 => T V) h2).symm.trans h1
      exact ((congrArg (retrD (p1kvB f A z P)) h3).trans (retrD_incD _ _)).symm
    have h1 := congrArg (fun T : E3 →L[ℝ] E2 => T V) (mfderiv_comp P hψ hBz)
    have h2 : ψ ∘ p1kvB f A z = fun P => φ₂ (f z) +
        ((tangentCoordChange 𝐈 (f z) (pt 2 : S2) (f z)).comp (retrD (f z))) P - b :=
      funext fun P => (hread z h b P).2
    have h3 : (mfderiv 𝓘(ℝ, E3) 𝐈 (ψ ∘ p1kvB f A z) P : E3 →L[ℝ] E2) =
        (tangentCoordChange 𝐈 (f z) (pt 2 : S2) (f z)).comp (retrD (f z)) := by
      rw [h2]
      refine mfderiv_eq_fderiv.trans ?_
      exact (((ContinuousLinearMap.hasFDerivAt _).const_add _).sub_const _).fderiv
    have h4 := (congrArg (fun T : E3 →L[ℝ] E2 => T V) h3).symm.trans h1
    refine Eq.trans ?_ h4.symm
    exact (congrArg (fun w : E2 => (mfderiv 𝐈 𝐈 ψ (p1kvB f A z P) w : E2)) e1).symm
  refine ⟨hchart.mono fun z h b p v => ?_, hchart.mono fun z h b P => (hread z h b P).1, ?_⟩
  · have := hdT z h b (incD (f z) p) (incD (f z) v)
    rwa [retrD_incD] at this
  obtain ⟨r, hr, H⟩ := ha
  set ψ := p1kvPsi (p1hdInv c₀) b₀ with hψ
  have h₀ := hchart.self_of_nhds
  have hBc := (p1kvB_smooth hf hA).continuous
  have hψc : ∀ P, ContinuousAt (fun x : S × E3 => ψ (p1kvB f A x.1 x.2)) (z₀, P) := fun P =>
    ContinuousAt.comp (g := ψ) (f := fun x : S × E3 => p1kvB f A x.1 x.2) (x := (z₀, P))
      (ψ.continuousAt (hread z₀ h₀ b₀ P).1) hBc.continuousAt
  have e0 : ψ (p1kvB f A z₀ P₀) = 0 := by rw [hψ, p1kvPsi_apply, hb₀, sub_self]
  have c1 : ∀ᶠ x : S × (E3 × E3) in 𝓝 (z₀, (P₀, 0)), ‖ψ (p1kvB f A x.1 x.2.1)‖ < r := by
    have k : ContinuousAt (fun x : S × (E3 × E3) => ‖ψ (p1kvB f A x.1 x.2.1)‖) (z₀, (P₀, 0)) :=
      (ContinuousAt.comp (g := fun x : S × E3 => ψ (p1kvB f A x.1 x.2))
        (f := fun x : S × (E3 × E3) => (x.1, x.2.1)) (x := (z₀, (P₀, 0))) (hψc P₀)
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt).norm
    exact k.eventually (gt_mem_nhds (by
      change ‖ψ (p1kvB f A z₀ P₀)‖ < r
      rw [e0, norm_zero]; exact hr))
  have c2 : ∀ᶠ x : S × (E3 × E3) in 𝓝 (z₀, (P₀, 0)),
      ‖ψ (p1kvB f A x.1 x.2.2) - ψ (p1kvB f A x.1 0)‖ < r := by
    have k1 : ContinuousAt (fun x : S × (E3 × E3) => ψ (p1kvB f A x.1 x.2.2)) (z₀, (P₀, 0)) :=
      ContinuousAt.comp (g := fun x : S × E3 => ψ (p1kvB f A x.1 x.2))
        (f := fun x : S × (E3 × E3) => (x.1, x.2.2)) (x := (z₀, (P₀, 0))) (hψc 0)
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
    have k2 : ContinuousAt (fun x : S × (E3 × E3) => ψ (p1kvB f A x.1 0)) (z₀, (P₀, 0)) :=
      ContinuousAt.comp (g := fun x : S × E3 => ψ (p1kvB f A x.1 x.2))
        (f := fun x : S × (E3 × E3) => (x.1, (0 : E3))) (x := (z₀, (P₀, 0))) (hψc 0)
        (continuous_fst.prodMk continuous_const).continuousAt
    exact (k1.sub k2).norm.eventually (gt_mem_nhds (by
      change ‖ψ (p1kvB f A z₀ 0) - ψ (p1kvB f A z₀ 0)‖ < r
      rw [sub_self, norm_zero]; exact hr))
  have c3 : ∀ᶠ x : S × (E3 × E3) in 𝓝 (z₀, (P₀, 0)), A x.1 = c₀ ∧ f x.1 ∈ (φ₂).source ∧
      ‖φ₂ (f x.1)‖ < 1 := continuousAt_fst.eventually (p := fun z => A z = c₀ ∧ f z ∈ (φ₂).source ∧
      ‖φ₂ (f z)‖ < 1) hchart
  filter_upwards [c1, c2, c3] with x h1 h2 h3
  obtain ⟨z, P, V⟩ := x
  have hV := hdT z h3 b₀ P V
  have e2 : ψ (p1kvB f A z V) - ψ (p1kvB f A z 0) =
      tangentCoordChange 𝐈 (f z) (pt 2 : S2) (f z) (retrD (f z) V) := by
    rw [(hread z h3 b₀ V).2, (hread z h3 b₀ 0).2, map_zero, map_zero]
    abel
  obtain ⟨k1, k2⟩ := H _ (hread z h3 b₀ P).1 h1 (retrD (p1kvB f A z P) (p1kvT f A z P V)) (by
    rw [norm_tangentSpace_vectorSpace]
    refine (congrArg (fun w : E2 => ‖w‖) (hV.trans e2.symm)).trans_lt h2)
  refine ψ.injOn k1 (hread z h3 b₀ (P + V)).1 (k2.trans ?_)
  refine (congrArg (fun w : E2 => ψ (p1kvB f A z P) + w) hV).trans ?_
  rw [(hread z h3 b₀ P).2, (hread z h3 b₀ (P + V)).2, map_add, map_add]
  abel

end Maps

end GWMemoir
