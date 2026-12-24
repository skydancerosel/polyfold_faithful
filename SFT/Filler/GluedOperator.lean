import SFT.Filler.OrbitLoops
import SFT.Orbit.CauchyRiemannGluedOrbit

/-!
# The section of the filled version is the Cauchy–Riemann operator of the glued curve

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definition 3.19, Section 3.8, Lemma 3.3 and formula (3.55); *Lectures on Polyfolds and
Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`y = ⊕̄(r, q_p + h) ∈ Y` is the point with the coordinates `((r, p), h)`, `r ≥ 0` (`glueC`), and `w(s, t)` is its map in the coordinates
`(s, t) ↦ (σ⁺(s, t), σ⁻(s - R, t - ϑ))` of `Z_a`.

* `readP`, `readN`, `readGl`: maps on the punctured disks and on `Z_a` as functions of `(s, t) ∈ ℝ²` with values in `ℝ × ℝⁿ`; `readY y` for `y ∈ Y`.
* `glueZ_rhoOp`: `⊕̂_a ∘ π̂_a = ⊕̂_a`; `eq_of_glueZ_eq`: `⊕̂_a` is injective on the image of `π̂_a`.
* **`glueZ_crSec`**: for `0 < r < 1`, `⊕̂_a(crSec(v, h)) = ½(∂_s w + 𝐉(w̄) ∂_t w)` almost everywhere on `Z_a`, `w = readY y`.
* **`crSec_node`**: for `r = 0`, `crSec(v, h)` is the pair of the `½(∂_s w + 𝐉(w̄) ∂_t w)` for the two maps of `y = (0, u)`.
* **`crSec_eq_zero_iff`**: for `0 < r < 1`, `crSec(v, h) = 0` if and only if the glued curve is a solution almost everywhere.
* **`IsCR A y ξ`**: `ξ` represents the Cauchy–Riemann operator of the curve `y ∈ Y`, for `r > 0` and `r = 0`; `IsCR.unique`; **`isCR_crSec`** joins the two cases.
* `dbarAt_comp`: if `w = (b, Φ ∘ q)` for a map `q` into `Q` near `γ`, then this is the Cauchy–Riemann operator of `(b, q)` for `J̃`.

All statements hold for all `h`; the condition `π_v h = h` is not used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck SFT.Fredholm

noncomputable section

namespace SFT.Filler

open PointedDisk DiskPair

/-! ## 1. The hat gluing and `π̂_a` -/

section Hat

variable {ι : Type} [Fintype ι] {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}

private lemma glueZ_phi (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) (o : Option ι) :
    SFT.Orbit.glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m x o =
      (PhiHat ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m (x.1 o, x.2 o)).1 := rfl

private lemma rho_piHat (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) (o : Option ι) :
    ((rhoOp ℓ δ h0 hmono hβ a m x).1 o, (rhoOp ℓ δ h0 hmono hβ a m x).2 o) =
      piHatLvl ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m (x.1 o, x.2 o) := by
  change piHatT ℓ δ h0 hmono hβ m a (x.1 o, x.2 o) = _
  unfold piHatT
  rw [dif_pos ⟨ha, ha'⟩]

/-- **`⊕̂_a ∘ π̂_a = ⊕̂_a`.** -/
theorem glueZ_rhoOp (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) :
    SFT.Orbit.glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m (rhoOp ℓ δ h0 hmono hβ a m x) =
      SFT.Orbit.glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m x := funext fun o => by
  rw [glueZ_phi hβ ha ha', glueZ_phi hβ ha ha', rho_piHat hβ ha ha']
  exact (congrArg Prod.fst (phiHat_piHatLvl ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m (x.1 o, x.2 o))).trans rfl

/-- **`⊕̂_a` is injective on the image of `π̂_a`.** -/
theorem eq_of_glueZ_eq (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ) {x x' : (pairSc ℓ δ h0 hmono (Option ι)) m}
    (hx : rhoOp ℓ δ h0 hmono hβ a m x = x) (hx' : rhoOp ℓ δ h0 hmono hβ a m x' = x')
    (h : SFT.Orbit.glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m x = SFT.Orbit.glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m x') : x = x' := by
  have key : ∀ o, ((x.1 o, x.2 o) : (scFHat ℓ δ h0 hmono) m) = (x'.1 o, x'.2 o) := fun o => by
    have e : ∀ z : (pairSc ℓ δ h0 hmono (Option ι)) m, rhoOp ℓ δ h0 hmono hβ a m z = z →
        PhiHat ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m (z.1 o, z.2 o) =
          (SFT.Orbit.glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m z o, 0) := fun z hz => by
      have h1 := rho_piHat hβ ha ha' m z o
      rw [hz] at h1
      refine Prod.ext rfl ?_
      exact (piHatLvl_eq_self_iff ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m _).1 h1.symm
    have h2 := (e x hx).trans ((congrArg (fun f => (f o, 0)) h).trans (e x' hx').symm)
    have h3 := congrArg (PsiHat ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m) h2
    exact (psiHat_phiHat ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m _).symm.trans
      (h3.trans (psiHat_phiHat ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m _))
  exact Prod.ext (funext fun o => congrArg Prod.fst (key o)) (funext fun o => congrArg Prod.snd (key o))

end Hat

/-! ## 2. The maps in coordinates -/

section Read

variable {n : ℕ}

/-- `ℝ × ℝⁿ` with the values in `ℝ × (Fin n → ℝ)`. -/
def toT (p : Tgt n) : SFT.Orbit.Tgt (Fin n) := (p.1, fun i => p.2 i)

lemma toT_eq (p : Tgt n) : toT p = SFT.Orbit.vecE (Fin n) fun i => crd i p := rfl

lemma toT_add (p q : Tgt n) : toT (p + q) = toT p + toT q := rfl

variable {D : DiskPair}

/-- A map on the punctured lower disk in the coordinates `σ⁺`, for `s ≥ 0`. -/
def readP (x₀ : D.X.Dec) (f : D.X.Punct → Tgt n) (z : ℝ × ℝ) : SFT.Orbit.Tgt (Fin n) :=
  if h : 0 ≤ z.1 then toT (f (sigmaP x₀ (⟨z.1, h⟩, (z.2 : S1)))) else 0

/-- A map on the punctured upper disk in the coordinates `σ⁻`, for `s ≤ 0`. -/
def readN (y₀ : D.Y.Dec) (f : D.Y.Punct → Tgt n) (z : ℝ × ℝ) : SFT.Orbit.Tgt (Fin n) :=
  if h : z.1 ≤ 0 then toT (f (sigmaN y₀ (⟨z.1, h⟩, (z.2 : S1)))) else 0

/-- A map on `Z_a ⊂ D_x × D_y` in the coordinates `(s, t) ↦ (σ⁺(s, t), σ⁻(s - R, t - ϑ))`, `0 ≤ s ≤ R`. -/
def readGl (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (a : D.GluePar) (w : D.X.Pt × D.Y.Pt → Tgt n) (z : ℝ × ℝ) : SFT.Orbit.Tgt (Fin n) :=
  if h : 0 ≤ z.1 ∧ z.1 ≤ expProfile a.abs then toT (w (twoPt x₀ y₀ (⟨z.1, h.1⟩, (z.2 : S1))
    (lowPt (expProfile a.abs) (glTwist (GluePar.coord x₀ y₀ a) : S1) (⟨z.1, h.1⟩, (z.2 : S1)) h.2))) else 0

variable {o : WOrbitRN n} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The map `w` of a point `(r, (a, w))` of `Y`, `r > 0`. -/
def mapY (y : YD D o hβ) : D.X.Pt × D.Y.Pt → Tgt n := Sum.elim (fun _ _ => 0) (fun z => XDot.map hβ z.2) y

/-- **The curve of a point of `Y`** with `r > 0`, in the coordinates of `Z_a`. -/
def readY (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (y : YD D o hβ) : ℝ × ℝ → SFT.Orbit.Tgt (Fin n) := readGl x₀ y₀ (aBarY hβ y) (mapY hβ y)

variable {γ₀ : S1 → RN n} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-- **The curve of `⊕̄(r, q_p + h)`** is `q^x + ⊕_a(h)`, `0 ≤ s ≤ R`, `a = a(r, p)`. -/
theorem readY_glueBar {r : Ico (0 : ℝ) 1} (hr : 0 < (r : ℝ)) {p : Par4} (h : (WeightedOrbit.sc o) 0) (hp : ((r : ℝ), p) ∈ corePar o.T) :
    GluePar.coord x₀ y₀ (aBarY hβ (glueBar hβ (r, zdLift hγ₀ x₀ y₀ (p, h)))) = coreGl o.T ((r : ℝ), p) ∧
    ∀ (z : ℝ × ℝ) (h1 : 0 ≤ z.1) (h2 : z.1 ≤ glLength (coreGl o.T ((r : ℝ), p))),
      readY hβ x₀ y₀ (glueBar hβ (r, zdLift hγ₀ x₀ y₀ (p, h))) z =
        toT (stdP o.T (orbitLoop hγ₀) o.k p (⟨z.1, h1⟩, (z.2 : S1))) +
          toT (glueVal β (coreGl o.T ((r : ℝ), p)) h (⟨z.1, h1⟩, (z.2 : S1)) h2) := by
  have hV : (r, zdLift hγ₀ x₀ y₀ (p, h)) ∈ vSet D o := (mem_vSet_zdLift_iff hγ₀ x₀ y₀ r p h).2 hp
  have hV' : (r, zdLift hγ₀ x₀ y₀ (p, h)) ∈ vPos D o := ⟨hV, hr⟩
  have e1 : aBarY hβ (glueBar hβ (r, zdLift hγ₀ x₀ y₀ (p, h))) = aBar (r, zdLift hγ₀ x₀ y₀ (p, h)) := aBarY_glueBar hβ hV
  have e2 : GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ (p, h))) = coreGl o.T ((r : ℝ), p) := coord_aBar_zdLift hγ₀ x₀ y₀ hV
  have e3 : expProfile (aBar (r, zdLift hγ₀ x₀ y₀ (p, h))).abs = glLength (coreGl o.T ((r : ℝ), p)) := by rw [← e2, glLength_coord]
  have e4 : mapY hβ (glueBar hβ (r, zdLift hγ₀ x₀ y₀ (p, h))) = gluedFun β (r, zdLift hγ₀ x₀ y₀ (p, h)) := by
    rw [glueBar_glued hβ hr]; exact map_gluedPt hβ hV'
  refine ⟨by rw [e1, e2], fun z h1 h2 => ?_⟩
  have h3 := gluedFun_twoPt (β := β) hγ₀ x₀ y₀ hV' (⟨z.1, h1⟩, (z.2 : S1)) (by rw [e3]; exact h2)
  rw [readY, readGl, e1, e4, dif_pos ⟨h1, by rw [e3]; exact h2⟩, h3, ← toT_add]
  refine congrArg toT ?_
  have e5 : orbQ o γ₀ p.1 (p.2.2.1 : S1) z.1 (z.2 : S1) = stdP o.T (orbitLoop hγ₀) o.k p (⟨z.1, h1⟩, (z.2 : S1)) := by
    rw [stdP, natCast_zsmul]; rfl
  have key : ∀ (R : ℝ) (α : ℂ) (hR : z.1 ≤ R), R = glLength (coreGl o.T ((r : ℝ), p)) → α = coreGl o.T ((r : ℝ), p) →
      β (z.1 - R / 2) • (orbQ o γ₀ p.1 (p.2.2.1 : S1) z.1 (z.2 : S1) + valP h (⟨z.1, h1⟩, (z.2 : S1))) +
        β (-(z.1 - R / 2)) • (orbQ o γ₀ p.1 (p.2.2.1 : S1) z.1 (z.2 : S1) + valN h (lowPt R (glTwist α : S1) (⟨z.1, h1⟩, (z.2 : S1)) hR)) =
      stdP o.T (orbitLoop hγ₀) o.k p (⟨z.1, h1⟩, (z.2 : S1)) + glueVal β (coreGl o.T ((r : ℝ), p)) h (⟨z.1, h1⟩, (z.2 : S1)) h2 := by
    rintro R α hR rfl rfl
    rw [e5, smul_add, smul_add, add_add_add_comm, beta_add hβ, glueVal]
  exact key _ _ _ e3 e2

/-- An element of a scale of restrictions is determined by its values. -/
lemma vfn_ext {ι : Type} [Fintype ι] {I : Set ℝ} {E : ScBanach} (M : SFT.Orbit.SobModel I E) {f g : Option ι → E 0}
    (h : ∀ᵐ z ∂cyl, z.1 ∈ I → M.vfn f z = M.vfn g z) : f = g := funext fun o => by
  rw [← M.π_lift (m := 0) (f o), ← M.π_lift (m := 0) (g o)]
  refine (M.eq_iff 0 0 _ _).2 ?_
  filter_upwards [h] with z e hz
  exact congrFun ((SFT.Orbit.vecE ι).injective (e hz)) o

/-- **`ξ ∈ H^{2,δ}(D, ℝ × ℝⁿ)` represents the Cauchy–Riemann operator of the curve `y ∈ Y`**, for the endomorphisms `𝐉 = A` of `ℝ × ℝⁿ`: `π̂_a ξ = ξ` for
`a = a(y)`; for `r(y) > 0` the hat gluing `⊕̂_a ξ` is `½(∂_s w + 𝐉(w̄) ∂_t w)` almost everywhere on `Z_a`, `w = readY y`; for `y = (0, u)` the two components of
`ξ` are these expressions for the two maps of `u`. -/
structure IsCR (A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)) (y : YD D o hβ)
    (ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0) : Prop where
  rho : rhoOp 2 o.δ o.δ_pos.le o.δ_mono hβ (GluePar.coord x₀ y₀ (aBarY hβ y)) 0 ξ = ξ
  glued : 0 < (rBarY hβ y : ℝ) → ∀ᵐ z ∂cyl, z.1 ∈ Ioo 0 (glLength (GluePar.coord x₀ y₀ (aBarY hβ y))) → DifferentiableAt ℝ (readY hβ x₀ y₀ y) z ∧
    (SFT.Orbit.modZ 2 o.δ o.δ_pos.le o.δ_mono (glLength (GluePar.coord x₀ y₀ (aBarY hβ y)))).vfn (SFT.Orbit.glueZ 2 o.δ o.δ_pos.le o.δ_mono hβ
      (glLength (GluePar.coord x₀ y₀ (aBarY hβ y))) (glTwist (GluePar.coord x₀ y₀ (aBarY hβ y))) 0 ξ) z = SFT.Orbit.dbarAt A (readY hβ x₀ y₀ y) z
  node : ∀ u, y = YD.node hβ u →
    (∀ᵐ z ∂cyl, z.1 ∈ Ioi (0 : ℝ) → DifferentiableAt ℝ (readP x₀ u.1.1) z ∧
      (SFT.Orbit.modP 2 o.δ o.δ_pos.le o.δ_mono).vfn (m := 0) ξ.1 z = SFT.Orbit.dbarAt A (readP x₀ u.1.1) z) ∧
    ∀ᵐ z ∂cyl, z.1 ∈ Iio (0 : ℝ) → DifferentiableAt ℝ (readN y₀ u.1.2.2) z ∧
      (SFT.Orbit.modN 2 o.δ o.δ_pos.le o.δ_mono).vfn (m := 0) ξ.2 z = SFT.Orbit.dbarAt A (readN y₀ u.1.2.2) z

/-- **There is at most one such `ξ`.** -/
theorem IsCR.unique {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} {y : YD D o hβ}
    {ξ ξ' : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0} (h : IsCR hβ x₀ y₀ A y ξ) (h' : IsCR hβ x₀ y₀ A y ξ') : ξ = ξ' := by
  induction y using YD.ind with
  | h0 u =>
    obtain ⟨a1, a2⟩ := h.node u rfl
    obtain ⟨b1, b2⟩ := h'.node u rfl
    refine Prod.ext (vfn_ext (SFT.Orbit.modP 2 o.δ o.δ_pos.le o.δ_mono) ?_) (vfn_ext (SFT.Orbit.modN 2 o.δ o.δ_pos.le o.δ_mono) ?_)
    · filter_upwards [a1, b1] with z e e' hz using (e hz).2.trans (e' hz).2.symm
    · filter_upwards [a2, b2] with z e e' hz using (e hz).2.trans (e' hz).2.symm
  | h1 w =>
    have h1 : GluePar.coord x₀ y₀ (aBarY hβ (YD.glued hβ w)) ≠ 0 := coord_ne_zero x₀ y₀ (XDot.abs_ne hβ w.2)
    have h2 : ‖GluePar.coord x₀ y₀ (aBarY hβ (YD.glued hβ w))‖ < 1 / 2 := by
      rw [GluePar.norm_coord]; exact lt_trans (gluePar_abs_lt _) (by norm_num)
    refine eq_of_glueZ_eq hβ h1 h2 0 h.rho h'.rho (vfn_ext (SFT.Orbit.modZ 2 o.δ o.δ_pos.le o.δ_mono _) ?_)
    filter_upwards [h.glued w.1.2.1, h'.glued w.1.2.1] with z e e' hz using (e hz).2.trans (e' hz).2.symm

end Read

/-! ## 3. The Cauchy–Riemann operator -/

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n n' : ℕ}
  {H : StableHamiltonian E Q n'} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q}
  (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (hi : Injective (c.Φ ∘ γ.1)) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A) (p₀ : Par4) (v : ℝ × Par4)

/-- The orbit cylinder on the lower half-cylinder. -/
lemma toT_stdP (z : ℝ × ℝ) (h1 : 0 ≤ z.1) :
    toT (stdP (orbitRN P c hi h0 hmono).T (orbitLoop (hatLoop_mem (P := P) c hi h0 hmono)) (orbitRN P c hi h0 hmono).k (p₀ + v.2)
      (⟨z.1, h1⟩, (z.2 : S1))) = (c.dataAt γ.2 hA P.k (contDiff_phX p₀)).cylMap P.T (p₀ + v.2).1 v z := by
  refine Prod.ext rfl (funext fun i => ?_)
  have e : ((P.k : ℤ) • (z.2 : S1) + ((p₀ + v.2).2.2.1 : S1) : S1) = ((P.k * z.2 + phX p₀ v : ℝ) : S1) := by
    rw [AddCircle.coe_add, natCast_zsmul, ← nsmul_eq_mul, AddCircle.coe_nsmul]; rfl
  exact congrArg (fun t : S1 => c.Φ (γ.1 t) i) e

/-- The orbit cylinder on the upper half-cylinder. -/
lemma toT_stdN (z : ℝ × ℝ) (h1 : z.1 ≤ 0) :
    toT (stdN (orbitRN P c hi h0 hmono).T (orbitLoop (hatLoop_mem (P := P) c hi h0 hmono)) (orbitRN P c hi h0 hmono).k (p₀ + v.2)
      (⟨z.1, h1⟩, (z.2 : S1))) = (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)).cylMap P.T (p₀ + v.2).2.1 v z := by
  refine Prod.ext rfl (funext fun i => ?_)
  have e : ((P.k : ℤ) • (z.2 : S1) + ((p₀ + v.2).2.2.1 : S1) + (P.k : ℤ) • ((p₀ + v.2).2.2.2 : S1) : S1) =
      ((P.k * z.2 + phY P.k p₀ v : ℝ) : S1) := by
    rw [phY, Int.cast_natCast, AddCircle.coe_add, AddCircle.coe_add, natCast_zsmul, natCast_zsmul, ← nsmul_eq_mul, ← nsmul_eq_mul,
      AddCircle.coe_nsmul, AddCircle.coe_nsmul, add_assoc]
  exact congrArg (fun t : S1 => c.Φ (γ.1 t) i) e

/-- The Cauchy–Riemann expression depends only on the map near the point. -/
lemma dbarAt_congr {ι : Type} [Fintype ι] (A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι) {w w' : ℝ × ℝ → SFT.Orbit.Tgt ι} {z : ℝ × ℝ}
    (h : w =ᶠ[𝓝 z] w') : SFT.Orbit.dbarAt A w z = SFT.Orbit.dbarAt A w' z := by
  rw [SFT.Orbit.dbarAt, SFT.Orbit.dbarAt, h.fderiv_eq, h.eq_of_nhds]

variable (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (hE : c.Extends J A) {β : ℝ → ℝ} (hβ : IsCutoff β) {D : DiskPair} (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

variable (P) in
/-- The Cauchy–Riemann operator of the filled version, `ℓ = 2`: `crSec` for the data `OrbitChart.dataAt` and `OrbitChart.neck`. -/
abbrev orbCR (x : (ℝ × Par4) × (pairSc 3 δ h0.le hmono (Option (Fin n))) 0) : (pairSc 2 δ h0.le hmono (Option (Fin n))) 0 :=
  (c.neck γ.2 hA (k_ne_zero P) P.T p₀).crSec (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) le_rfl δ h0 hmono hβ x

variable (P) in
/-- The point `⊕̄(r, q_{p₀ + p} + h)` of `Y`, `v = (r, p)`, in the coordinates of two decorations. -/
abbrev orbPt (r : Ico (0 : ℝ) 1) (p : Par4) (h : (orbitSc n δ h0.le hmono) 0) : YD D (orbitRN P c hi h0 hmono) hβ :=
  glueBar hβ (r, zdLift (hatLoop_mem (P := P) c hi h0 hmono) x₀ y₀ (p₀ + p, h))

include hP hγ hE in
/-- **The section over `r > 0`** (formula (3.55)): let `v = (r, p) ∈ D`, `0 < r < 1`, `a = a(v)`, `R = φ(|a|)`, `y = ⊕̄(r, q_{p₀ + p} + h)`, and let `w = readY y`
be the curve of `y` in the coordinates of `Z_a`.  Almost everywhere on `Z_a` the map `w` is differentiable and `⊕̂_a(crSec(v, h)) = ½(∂_s w + 𝐉(w̄) ∂_t w)`. -/
theorem glueZ_crSec (r : Ico (0 : ℝ) 1) (hr : 0 < (r : ℝ)) (p : Par4) (hv : ((r : ℝ), p) ∈ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).D)
    (h : (orbitSc n δ h0.le hmono) 0) :
    let a := (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a ((r : ℝ), p)
    let y := orbPt P c hi h0 hmono p₀ hβ x₀ y₀ r p h
    GluePar.coord x₀ y₀ (aBarY hβ y) = a ∧ ∀ᵐ z ∂cyl, z.1 ∈ Ioo 0 (glLength a) → DifferentiableAt ℝ (readY hβ x₀ y₀ y) z ∧
      (SFT.Orbit.modZ 2 δ h0.le hmono (glLength a)).vfn (SFT.Orbit.glueZ 2 δ h0.le hmono hβ (glLength a) (glTwist a) 0
        (orbCR P c h0 hmono hA p₀ hβ (((r : ℝ), p), unswapSc n δ h0.le hmono 0 h))) z = SFT.Orbit.dbarAt A (readY hβ x₀ y₀ y) z := by
  intro a y
  obtain ⟨h1, h2⟩ := readY_glueBar hβ (hatLoop_mem (P := P) c hi h0 hmono) x₀ y₀ hr h hv
  refine ⟨h1, ?_⟩
  have ha0 : a ≠ 0 := (coreGl_adapted P.T_pos hr hv).1
  have ha : ‖a‖ < 1 / 4 := hv.2
  obtain ⟨u, w, rfl⟩ := exists_reps h
  set G : ℝ × ℝ → SFT.Orbit.Tgt (Fin n) := fun z => SFT.Orbit.vecE (Fin n) fun i =>
    repC (two_le_three_add 0) (plusRep hβ (glLength a) (glTwist a) (u i) (w i)) (z.1, (z.2 : S1)) with hG
  have hGc : Continuous G := (SFT.Orbit.vecE (Fin n)).continuous.comp (continuous_pi fun i =>
    (continuous_repC _ _).comp (continuous_fst.prodMk (continuous_coeCircle.comp continuous_snd)))
  have hGv : ∀ᵐ z ∂cyl, z.1 ∈ Ioo 0 (glLength a) → (SFT.Orbit.modZ 3 δ h0.le hmono (glLength a)).vfn
      (SFT.Orbit.glueZ 3 δ h0.le hmono hβ (glLength a) (glTwist a) 0 (pairMk 0 u w)) z = G z := by
    have e : ∀ o, SFT.Orbit.glueZ 3 δ h0.le hmono hβ (glLength a) (glTwist a) 0 (pairMk 0 u w) o =
        (SFT.Orbit.modZ 3 δ h0.le hmono (glLength a)).π 0 (plusRep hβ (glLength a) (glTwist a) (u o) (w o)) := fun o =>
      (((SFT.Orbit.modZ 3 δ h0.le hmono (glLength a)).π 0).map_add _ _).symm
    filter_upwards [ae_all_iff.2 fun o => (SFT.Orbit.modZ 3 δ h0.le hmono (glLength a)).fn_π (m := 0)
      (plusRep hβ (glLength a) (glTwist a) (u o) (w o)), ae_all_iff.2 fun o => repC_ae (two_le_three_add 0)
      (plusRep hβ (glLength a) (glTwist a) (u o) (w o))] with z e1 e2 hz
    exact congrArg (SFT.Orbit.vecE (Fin n)) (funext fun o => ((congrArg (fun f => (SFT.Orbit.modZ 3 δ h0.le hmono (glLength a)).fn f z) (e o)).trans
      (e1 o hz)).trans (e2 o))
  have h3 := SFT.Orbit.glueZ_crGlue (ℓ := 2) le_rfl hβ ha0 ha (matching_dataAt c γ.2 hA (k_ne_zero P) p₀ hv hr)
    (isHol_dataAt hP hγ c hA hE (contDiff_phX p₀) ((r : ℝ), p)) (p₀ + p).1 (pairMk 0 u w) hGc.continuousOn hGv
  filter_upwards [h3] with z e hz
  obtain ⟨d1, d2⟩ := e hz
  have h4 : readY hβ x₀ y₀ y =ᶠ[𝓝 z] (c.dataAt γ.2 hA P.k (contDiff_phX p₀)).cylMap P.T (p₀ + p).1 ((r : ℝ), p) + G := by
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hz] with z' hz'
    refine (h2 z' hz'.1.le hz'.2.le).trans (congrArg₂ (· + ·) (toT_stdP c hi h0 hmono hA p₀ ((r : ℝ), p) z' hz'.1.le) ?_)
    exact congrArg (SFT.Orbit.vecE (Fin n)) (funext fun i => glueVal_mk hβ u w _ _ i)
  refine ⟨d1.congr_of_eventuallyEq h4, ?_⟩
  rw [dbarAt_congr A h4]
  refine Eq.trans ?_ d2
  refine congrArg (fun f => (SFT.Orbit.modZ 2 δ h0.le hmono (glLength a)).vfn f z) ?_
  exact glueZ_rhoOp hβ ha0 (by linarith) 0 _

include hP hγ hE in
/-- **`crSec(v, h) = 0` if and only if the glued curve is a solution** almost everywhere on `Z_a`, for `0 < r < 1`. -/
theorem crSec_eq_zero_iff (r : Ico (0 : ℝ) 1) (hr : 0 < (r : ℝ)) (p : Par4) (hv : ((r : ℝ), p) ∈ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).D)
    (h : (orbitSc n δ h0.le hmono) 0) :
    orbCR P c h0 hmono hA p₀ hβ (((r : ℝ), p), unswapSc n δ h0.le hmono 0 h) = 0 ↔
      ∀ᵐ z ∂cyl, z.1 ∈ Ioo 0 (glLength ((c.neck γ.2 hA (k_ne_zero P) P.T p₀).a ((r : ℝ), p))) →
        SFT.Orbit.dbarAt A (readY hβ x₀ y₀ (orbPt P c hi h0 hmono p₀ hβ x₀ y₀ r p h)) z = 0 := by
  have h1 := (glueZ_crSec c hi h0 hmono hA p₀ hP hγ hE hβ x₀ y₀ r hr p hv h).2
  have ha0 : (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a ((r : ℝ), p) ≠ 0 := (coreGl_adapted P.T_pos hr hv).1
  have ha : ‖(c.neck γ.2 hA (k_ne_zero P) P.T p₀).a ((r : ℝ), p)‖ < 1 / 2 := lt_trans hv.2 (by norm_num)
  set a := (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a ((r : ℝ), p)
  set ξ := orbCR P c h0 hmono hA p₀ hβ (((r : ℝ), p), unswapSc n δ h0.le hmono 0 h) with hξ
  let M := SFT.Orbit.modZ 2 δ h0.le hmono (glLength a)
  have h0' : ∀ᵐ z ∂cyl, z.1 ∈ Ioo 0 (glLength a) → M.vfn (m := 0) (fun _ : Option (Fin n) => 0) z = 0 := by
    have e := fun _ : Option (Fin n) => M.fn_π (m := 0) 0
    filter_upwards [ae_all_iff.2 e, Lp.coeFn_zero ℝ 2 cyl] with z e1 e2 hz
    refine (congrArg (SFT.Orbit.vecE (Fin n)) (funext fun o => ?_)).trans (map_zero (SFT.Orbit.vecE (Fin n)))
    have e3 := e1 o hz
    rw [map_zero] at e3
    exact e3.trans e2
  constructor
  · intro e
    filter_upwards [h1, h0'] with z e1 e2 hz
    rw [← (e1 hz).2, e, map_zero]
    exact e2 hz
  · intro e
    have h2 : rhoOp 2 δ h0.le hmono hβ a 0 ξ = ξ := rhoOp_idem hβ ha 0 _
    refine eq_of_glueZ_eq hβ ha0 ha 0 h2 (map_zero _) (funext fun o => ?_)
    rw [map_zero]
    set f := SFT.Orbit.glueZ 2 δ h0.le hmono hβ (glLength a) (glTwist a) 0 ξ
    rw [← M.π_lift (m := 0) (f o)]
    refine Eq.trans ?_ (map_zero (M.π 0))
    refine (M.eq_iff 0 0 _ _).2 ?_
    filter_upwards [h1, e, Lp.coeFn_zero ℝ 2 cyl] with z e1 e2 e3 hz
    have e4 : M.vfn f z = 0 := (e1 hz).2.trans (e2 hz)
    have e5 := congrFun ((SFT.Orbit.vecE (Fin n)).map_eq_zero_iff.1 e4) o
    exact e5.trans e3.symm

include hP hγ hE in
/-- **The section at `r = 0`**: `y = ⊕̄(0, u) = (0, u)`, and `crSec((0, p), h)` is the pair of the `½(∂_s w + 𝐉(w̄) ∂_t w)` for the two maps `w` of `u`,
in the coordinates `σ⁺` and `σ⁻`. -/
theorem crSec_node (p : Par4) (h : (orbitSc n δ h0.le hmono) 0) :
    let u : ZD D (orbitRN P c hi h0 hmono) := zdLift (hatLoop_mem (P := P) c hi h0 hmono) x₀ y₀ (p₀ + p, h)
    let ξ := orbCR P c h0 hmono hA p₀ hβ (((0 : ℝ), p), unswapSc n δ h0.le hmono 0 h)
    orbPt P c hi h0 hmono p₀ hβ x₀ y₀ ⟨0, le_rfl, one_pos⟩ p h = YD.node hβ u ∧
    (∀ᵐ z ∂cyl, z.1 ∈ Ioi (0 : ℝ) → DifferentiableAt ℝ (readP x₀ u.1.1) z ∧
      (SFT.Orbit.modP 2 δ h0.le hmono).vfn (m := 0) ξ.1 z = SFT.Orbit.dbarAt A (readP x₀ u.1.1) z) ∧
    ∀ᵐ z ∂cyl, z.1 ∈ Iio (0 : ℝ) → DifferentiableAt ℝ (readN y₀ u.1.2.2) z ∧
      (SFT.Orbit.modN 2 δ h0.le hmono).vfn (m := 0) ξ.2 z = SFT.Orbit.dbarAt A (readN y₀ u.1.2.2) z := by
  intro u ξ
  have ha : (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a ((0 : ℝ), p) = 0 := coreGl_zero P.T (p₀ + p)
  obtain ⟨U, W, rfl⟩ := exists_reps h
  have hξ : ξ = ((c.dataAt γ.2 hA P.k (contDiff_phX p₀)).crLvl (SFT.Orbit.dpP le_rfl δ h0.le hmono) 0 (((0 : ℝ), p), (pairMk (ℓ := 3) 0 U W).1),
      (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)).crLvl (SFT.Orbit.dpN le_rfl δ h0.le hmono) 0 (((0 : ℝ), p), (pairMk (ℓ := 3) 0 U W).2)) := by
    change rhoOp 2 δ h0.le hmono hβ _ 0 _ = _
    rw [ha, rhoOp_zero]
    exact SFT.Orbit.crGlue_zero le_rfl δ h0.le hmono hβ _ _ 0 _ _
  refine ⟨glueBar_node hβ rfl, ?_, ?_⟩
  · set G : ℝ × ℝ → SFT.Orbit.Tgt (Fin n) := fun z => SFT.Orbit.vecE (Fin n) fun i => repC (two_le_three_add 0) (U i) (z.1, (z.2 : S1)) with hG
    have hGc : Continuous G := (SFT.Orbit.vecE (Fin n)).continuous.comp (continuous_pi fun i =>
      (continuous_repC _ _).comp (continuous_fst.prodMk (continuous_coeCircle.comp continuous_snd)))
    have hGv : ∀ᵐ z ∂cyl, z ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 →
        (SFT.Orbit.modP 3 δ h0.le hmono).vfn (m := 0) (pairMk (ℓ := 3) (h0 := h0.le) (hmono := hmono) 0 U W).1 z = G z := by
      filter_upwards [ae_all_iff.2 fun o => (SFT.Orbit.modP 3 δ h0.le hmono).fn_π (m := 0) (U o),
        ae_all_iff.2 fun o => repC_ae (two_le_three_add 0) (U o)] with z e1 e2 hz
      exact congrArg (SFT.Orbit.vecE (Fin n)) (funext fun o => (e1 o hz.1).trans (e2 o))
    have h3 := (c.dataAt γ.2 hA P.k (contDiff_phX p₀)).crLvl_eq_dbar_on (SFT.Orbit.dpP le_rfl δ h0.le hmono)
      (isHol_dataAt hP hγ c hA hE (contDiff_phX p₀) ((0 : ℝ), p)) (p₀ + p).1 (isOpen_Ioi.prod isOpen_Ioo) subset_rfl _ hGc.continuousOn hGv
    filter_upwards [h3, SFT.Orbit.ae_openStrip] with z e e' hz
    obtain ⟨d1, d2⟩ := e ⟨hz, e'.2⟩
    have h4 : readP x₀ u.1.1 =ᶠ[𝓝 z] (c.dataAt γ.2 hA P.k (contDiff_phX p₀)).cylMap P.T (p₀ + p).1 ((0 : ℝ), p) + G := by
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hz] with z' hz'
      have hz1 : (0 : ℝ) ≤ z'.1 := le_of_lt hz'
      rw [readP, dif_pos hz1]
      refine (congrArg toT (zdLift_fst_std (hatLoop_mem (P := P) c hi h0 hmono) x₀ y₀ (p₀ + p) _ _)).trans ((toT_add _ _).trans ?_)
      refine congrArg₂ (· + ·) (toT_stdP (P := P) c hi h0 hmono hA p₀ ((0 : ℝ), p) z' hz1) ?_
      exact congrArg (SFT.Orbit.vecE (Fin n)) (funext fun i => valP_mk U W _ i)
    refine ⟨(((c.dataAt γ.2 hA P.k (contDiff_phX p₀)).hasFDerivAt_cylMap _ _ _ z).differentiableAt.add d1).congr_of_eventuallyEq h4, ?_⟩
    rw [dbarAt_congr A h4, hξ]
    exact d2
  · set G : ℝ × ℝ → SFT.Orbit.Tgt (Fin n) := fun z => SFT.Orbit.vecE (Fin n) fun i => repC (two_le_three_add 0) (W i) (z.1, (z.2 : S1)) with hG
    have hGc : Continuous G := (SFT.Orbit.vecE (Fin n)).continuous.comp (continuous_pi fun i =>
      (continuous_repC _ _).comp (continuous_fst.prodMk (continuous_coeCircle.comp continuous_snd)))
    have hGv : ∀ᵐ z ∂cyl, z ∈ Iio (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 →
        (SFT.Orbit.modN 3 δ h0.le hmono).vfn (m := 0) (pairMk (ℓ := 3) (h0 := h0.le) (hmono := hmono) 0 U W).2 z = G z := by
      filter_upwards [ae_all_iff.2 fun o => (SFT.Orbit.modN 3 δ h0.le hmono).fn_π (m := 0) (W o),
        ae_all_iff.2 fun o => repC_ae (two_le_three_add 0) (W o)] with z e1 e2 hz
      exact congrArg (SFT.Orbit.vecE (Fin n)) (funext fun o => (e1 o hz.1).trans (e2 o))
    have h3 := (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)).crLvl_eq_dbar_on (SFT.Orbit.dpN le_rfl δ h0.le hmono)
      (isHol_dataAt hP hγ c hA hE (contDiff_phY P.k p₀) ((0 : ℝ), p)) (p₀ + p).2.1 (isOpen_Iio.prod isOpen_Ioo) subset_rfl _ hGc.continuousOn hGv
    filter_upwards [h3, SFT.Orbit.ae_openStrip] with z e e' hz
    obtain ⟨d1, d2⟩ := e ⟨hz, e'.2⟩
    have h4 : readN y₀ u.1.2.2 =ᶠ[𝓝 z] (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)).cylMap P.T (p₀ + p).2.1 ((0 : ℝ), p) + G := by
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hz] with z' hz'
      have hz1 : z'.1 ≤ 0 := le_of_lt hz'
      rw [readN, dif_pos hz1]
      refine (congrArg toT (zdLift_snd_std (hatLoop_mem (P := P) c hi h0 hmono) x₀ y₀ (p₀ + p) _ _)).trans ((toT_add _ _).trans ?_)
      refine congrArg₂ (· + ·) (toT_stdN (P := P) c hi h0 hmono hA p₀ ((0 : ℝ), p) z' hz1) ?_
      exact congrArg (SFT.Orbit.vecE (Fin n)) (funext fun i => valN_mk U W _ i)
    refine ⟨(((c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)).hasFDerivAt_cylMap _ _ _ z).differentiableAt.add d1).congr_of_eventuallyEq h4, ?_⟩
    rw [dbarAt_congr A h4, hξ]
    exact d2

include hP hγ hE in
/-- **`crSec(v, h)` represents the Cauchy–Riemann operator of the curve `⊕̄(r, q_{p₀ + p} + h)`**, for all `v = (r, p) ∈ D`, `0 ≤ r < 1`, and all `h`. -/
theorem isCR_crSec (r : Ico (0 : ℝ) 1) (p : Par4) (hv : ((r : ℝ), p) ∈ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).D) (h : (orbitSc n δ h0.le hmono) 0) :
    IsCR hβ x₀ y₀ A (orbPt P c hi h0 hmono p₀ hβ x₀ y₀ r p h)
      (orbCR P c h0 hmono hA p₀ hβ (((r : ℝ), p), unswapSc n δ h0.le hmono 0 h)) := by
  have ha : ‖(c.neck γ.2 hA (k_ne_zero P) P.T p₀).a ((r : ℝ), p)‖ < 1 / 2 := lt_trans hv.2 (by norm_num)
  have key : GluePar.coord x₀ y₀ (aBarY hβ (orbPt P c hi h0 hmono p₀ hβ x₀ y₀ r p h)) = (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a ((r : ℝ), p) := by
    have hV := (mem_vSet_zdLift_iff (hatLoop_mem (P := P) c hi h0 hmono) x₀ y₀ r (p₀ + p) h).2 hv
    exact (congrArg _ (aBarY_glueBar hβ hV)).trans (coord_aBar_zdLift (hatLoop_mem (P := P) c hi h0 hmono) x₀ y₀ hV)
  refine ⟨?_, fun hr => ?_, fun u hu => ?_⟩
  · rw [key]; exact rhoOp_idem hβ ha 0 _
  · have hr' : 0 < (r : ℝ) := by rwa [rBarY_glueBar] at hr
    rw [key]
    exact (glueZ_crSec c hi h0 hmono hA p₀ hP hγ hE hβ x₀ y₀ r hr' p hv h).2
  · have hr : (r : ℝ) = 0 := by
      have e := congrArg (fun y => (rBarY hβ y : ℝ)) hu
      simpa only [rBarY_glueBar, rBarY_node] using e
    obtain rfl : r = ⟨0, le_rfl, one_pos⟩ := Subtype.ext hr
    obtain ⟨e1, e2⟩ := crSec_node c hi h0 hmono hA p₀ hP hγ hE hβ x₀ y₀ p h
    obtain rfl := YD.node_injective hβ (e1.symm.trans hu)
    exact e2

omit [T2Space Q] in
include hE in
/-- **The operator in `Q`**: for `w = (b, Φ ∘ q)`, `q` a map into `Q` with `q(z) ∈ U`, the expression `½(∂_s w + 𝐉(w̄) ∂_t w)` at `z` is the image under
`id × dΦ` of `½(∂_s + J̃ ∂_t)(b, q)`. -/
theorem dbarAt_comp {b : ℝ × ℝ → ℝ} {q : ℝ × ℝ → Q} {z : ℝ × ℝ} (hb : DifferentiableAt ℝ b z) (hq : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) q z)
    (hU : q z ∈ c.U) (bt : ℝ) (qs qt : E) (h1 : bt = fderiv ℝ b z (0, 1)) (h2 : qs = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) q z ((1, 0) : ℝ × ℝ))
    (h3 : qt = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) q z ((0, 1) : ℝ × ℝ)) :
    SFT.Orbit.dbarAt A (fun z => (b z, c.Φ (q z))) z = (1 / 2 : ℝ) • ((fderiv ℝ b z (1, 0), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) c.Φ (q z) qs) +
      ((J.Jtilde (q z) (bt, qt)).1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) c.Φ (q z) (J.Jtilde (q z) (bt, qt)).2)) := by
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] (Fin n → ℝ), L = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) c.Φ (q z) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ × ℝ →L[ℝ] E, K = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) q z := ⟨_, rfl⟩
  have e1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) c.Φ (q z) L := by
    rw [hL]; exact ((c.smooth.contMDiffAt (c.isOpen.mem_nhds hU)).mdifferentiableAt (by simp)).hasMFDerivAt
  have e2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) q z K := by rw [hK]; exact hq.hasMFDerivAt
  have e3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℝ) (c.Φ ∘ q) z (L.comp K) := HasMFDerivAt.comp z e1 e2
  have e4 : HasFDerivAt (fun z => (b z, c.Φ (q z))) ((fderiv ℝ b z).prod (L.comp K)) z := hb.hasFDerivAt.prodMk e3.hasFDerivAt
  have e5 : qs = K (1, 0) := by rw [hK]; exact h2
  have e6 : qt = K (0, 1) := by rw [hK]; exact h3
  have e7 := hE (q z) hU bt qt
  rw [← hL] at e7 ⊢
  rw [SFT.Orbit.dbarAt, e4.fderiv, ← e7, h1, e5, e6]
  rfl

end Operator

end SFT.Filler
