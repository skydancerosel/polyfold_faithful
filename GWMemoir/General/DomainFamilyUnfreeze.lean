import GWMemoir.General.DomainFamilyThaw
import GWMemoir.General.DomainFamilyProfile
import GWMemoir.General.MarkedGluing

/-!
# From the frozen surface to the glued surfaces

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 17–20.

Let `Y ≅ (S_{c₀}, k₀)`.  The surfaces which are glued from `Y` at the nodal pairs with `c₀ = 0` are isomorphic to
surfaces `S_c`, `c` near `c₀`.

## Main results

* `GluingProfile.mul`: for both gluing profiles the parameter `a'` with `c(a') = c(a) u`; `const_mul`,
  **`contDiffAt_mul`**.
* `relabel`: the identification of the surfaces for equal parameters.
* `FrozenBase.unfz`: the maps `Y_{d(c)} → S_c`, inverse to `FrozenBase.fz`; **`FrozenBase.exists_iso_unfz`**,
  **`FrozenBase.coreSmoothAt_unfz`**.
* `FrozenBase.unfreeze`: the maps to the surfaces glued with the larger discs, for `FrozenBase.ofIso`;
  **`FrozenBase.exists_iso_unfreeze`**, **`FrozenBase.coreSmoothAt_unfreeze`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

/-! ### The gluing profiles -/

namespace GluingProfile

variable {κ : GluingProfile} {a u : ℂ}

lemma const_eq_zero_iff : κ.const a = 0 ↔ a = 0 := by
  cases κ
  · exact gluingConst_eq_zero_iff
  · exact Iff.rfl

/-- **The gluing parameter `a'` with `c(a') = c(a) u`.** -/
def mul : GluingProfile → ℂ × ℂ → ℂ
  | exponential => mulPar
  | logarithmic => fun p => p.1 * p.2

@[simp] lemma mul_zero_left (u : ℂ) : κ.mul (0, u) = 0 := by
  cases κ
  · exact mulPar_zero_left u
  · exact zero_mul u

lemma const_mul (hu : u ≠ 0) (h : ‖κ.const a * u‖ < 1) : κ.const (κ.mul (a, u)) = κ.const a * u := by
  cases κ
  · exact gluingConst_mulPar hu h
  · rfl

/-- `a'` is a smooth function of `(a, u)`, also at `a = 0`. -/
theorem contDiffAt_mul (hu : u ≠ 0) (h : ‖κ.const a * u‖ < 1) : ContDiffAt ℝ ∞ κ.mul (a, u) := by
  cases κ
  · exact contDiffAt_mulPar hu h
  · exact contDiffAt_fst.mul contDiffAt_snd

end GluingProfile

/-! ### Equal parameters -/

section Relabel

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X}

/-- The identification of the surfaces `S_c` and `S_{c'}` for `c = c'`. -/
def relabel (𝒟 : SmallDiskStructure X) (c c' : PlumbingPar X) (ζ : 𝒟.Glued c) : 𝒟.Glued c' :=
  𝒟.proj c' (GluingRel.rep (G := 𝒟.plumb c) ζ)

lemma relabel_self (c : PlumbingPar X) (ζ : 𝒟.Glued c) : relabel 𝒟 c c ζ = ζ :=
  GluingRel.proj_rep (G := 𝒟.plumb c) ζ

lemma relabel_proj {c c' : PlumbingPar X} (h : c = c') (p : X.S) : relabel 𝒟 c c' (𝒟.proj c p) = 𝒟.proj c' p := by
  subst h; exact relabel_self c _

theorem exists_iso_relabel {c c' : PlumbingPar X} {k k' : AlmostComplexStructure E2 X.S} (h : c = c') (hkk : k = k')
    (hk : 𝒟.AgreesOn k) (hk' : 𝒟.AgreesOn k') :
    ∃ φ : (𝒟.glueC c k hk).Iso (𝒟.glueC c' k' hk'), ∀ ζ, φ.φ ζ = relabel 𝒟 c c' ζ := by
  subst h hkk
  exact ⟨NodalSurface.Iso.refl _, fun ζ => (relabel_self c ζ).symm⟩

theorem coreSmoothAt_relabel {T W : Type*} [TopologicalSpace T] [NormedAddCommGroup W] [NormedSpace ℝ W] (θ : T → W)
    {c c' : T → PlumbingPar X} {t₀ : T} (hc : ContinuousAt c t₀) (h : ∀ᶠ t in 𝓝 t₀, c t = c' t) :
    CoreSmoothAt 𝒟 𝒟 θ c c' (fun t => relabel 𝒟 (c t) (c' t)) t₀ := by
  refine coreSmoothAt_of_proj (NodalSurface.Iso.refl X) ?_ hc
  filter_upwards [h] with t ht p hp
  exact ⟨by rw [← ht]; exact hp, relabel_proj ht p⟩

end Relabel

/-! ### The inverse maps -/

namespace FrozenBase

section Inverse

variable {m : ℕ} {X Y : NodalSurface m} {B : FrozenBase X Y} (T : TwistFamily B.𝒟 B.c₀)
  {c : PlumbingPar X} (hc : c.1 ∈ T.V) {p s : X.S} {k : AlmostComplexStructure E2 X.S} (hk : B.𝒟.AgreesOn k)

/-- **The maps `Y_{d(c)} → S_c`.** -/
def unfz (c : PlumbingPar X) : B.discs.Glued (B.par c) → B.𝒟.Glued c :=
  have := glued_nonempty B.𝒟 c
  invFun (fz T c)

include hc in
lemma fz_bijective : Bijective (fz T c) := by
  obtain ⟨φ, hφ⟩ := exists_iso_fz T hc B.agrees
  have : fz T c = φ.φ := funext fun ζ => (hφ ζ).symm
  rw [this]; exact φ.φ.bijective

include hc in
lemma unfz_fz (ζ : B.𝒟.Glued c) : unfz T c (fz T c ζ) = ζ :=
  have := glued_nonempty B.𝒟 c
  leftInverse_invFun (fz_bijective T hc).1 ζ

include hc in
/-- Outside of the frozen discs the maps are induced by the projection `S° → Y`. -/
lemma unfz_proj_of_free (hp : p ∈ B.𝒟.dom c) (h : B.Free p) :
    unfz T c (B.discs.proj (B.par c) (B.q p)) = B.𝒟.proj c p := by
  rw [← fz_proj_of_free T hc hp h, unfz_fz T hc]

lemma unfz_base (hp : p ∈ B.𝒟.dom B.c₀) :
    unfz T B.c₀ (B.discs.proj (B.par B.c₀) (B.q p)) = B.𝒟.proj B.c₀ p := by
  rw [← fz_base T hp, unfz_fz T T.mem]

/-- The surfaces which are glued from `(Y, K(k, c))` are the surfaces `(S_c, k)`. -/
theorem exists_iso_unfz : ∃ φ : (B.discs.glueC (B.par c) (K T (⟨k, hk⟩, c)) (K_agreesOn T hc)).Iso
    (B.𝒟.glueC c k hk), ∀ ζ, φ.φ ζ = unfz T c ζ := by
  obtain ⟨φ, hφ⟩ := exists_iso_fz T hc hk
  refine ⟨φ.symm, fun ζ => ?_⟩
  have h1 : φ.φ (φ.symm.φ ζ) = ζ := φ.φ.apply_symm_apply ζ
  conv_rhs => rw [← h1, hφ, unfz_fz T hc]

variable (B) in
/-- The parameters `d(c)` are smooth functions of `c`. -/
lemma smoothPar_par (c : PlumbingPar X) :
    SmoothPar (Subtype.val : PlumbingPar X → X.nodes → ℂ) B.par c :=
  ⟨fun w e => w (B.upEdge e), contDiffAt_pi.2 fun _ => (contDiff_apply ℝ ℂ _).contDiffAt,
    Eventually.of_forall fun _ => rfl⟩

include hc in
/-- **The maps `Y_{d(c)} → S_c` form a core-smooth family** in the parameter `c`. -/
theorem coreSmoothAt_unfz : CoreSmoothAt B.discs B.𝒟 (Subtype.val : PlumbingPar X → X.nodes → ℂ) B.par id
    (unfz T) c := by
  obtain ⟨φ, hφ⟩ := exists_iso_fz T hc B.agrees
  refine CoreSmoothAt.inv (coreSmoothAt_fz T hc) continuous_subtype_val.continuousAt continuousAt_id
    (B.smoothPar_par c) φ.φ (fun ζ => (hφ ζ).symm) (fun p hp hn => ?_) ?_
  · have h0 : c.at' ⟨p, hn⟩ = 0 := (nodal_mem_dom_iff ⟨p, hn⟩).1 hp
    have h1 : B.c₀.at' ⟨p, hn⟩ = 0 := by_contra fun h => T.ne _ hc _ h h0
    have h2 : B.Free p := free_nodal (x := ⟨p, hn⟩) h1
    have h3 : B.q p ∈ B.discs.dom (B.par c) := by
      have := q_symm_mem_dom T hc hp
      rwa [symm_free T h2] at this
    exact ⟨B.q p, h3, q_mem_nodalPts h1, (fz_proj_of_free T hc hp h2).symm⟩
  · have h1 : ContinuousAt (fun c : PlumbingPar X => c.1) c := continuous_subtype_val.continuousAt
    filter_upwards [h1.eventually (T.isOpen.mem_nhds hc)] with c' h' ζ using unfz_fz T h' ζ

end Inverse

/-! ### The larger discs -/

section Unfreeze

variable {m : ℕ} {X Y : NodalSurface m} {k : AlmostComplexStructure E2 X.S} {𝒟 : SmallDiskStructure X} {l : SphereScale} {c₀ : PlumbingPar X} {k₀ : AlmostComplexStructure E2 X.S}
  {h₀ : IsShort l c₀} {hk₀ : 𝒟.AgreesOn k₀} {ψ : (𝒟.glueC c₀ k₀ hk₀).Iso Y}
  (T : TwistFamily (ofIso l h₀ hk₀ ψ).𝒟 (ofIso l h₀ hk₀ ψ).c₀) {c : PlumbingPar X}

/-- **The maps `Y_{d(l² c)} → S_c`.** -/
def unfreeze (c : PlumbingPar X) (ζ : (ofIso l h₀ hk₀ ψ).discs.Glued ((ofIso l h₀ hk₀ ψ).par (innerPar l c))) :
    𝒟.Glued c := innerMap 𝒟 l c (unfz T (innerPar l c) ζ)

variable (hs : IsShort l c) (hc : (innerPar l c).1 ∈ T.V)

include hs in
/-- **The surfaces glued from `(Y, K(k, l² c))` are the surfaces `(S_c, k)`.** -/
theorem exists_iso_unfreeze (hk : 𝒟.AgreesOn k) :
    ∃ φ : ((ofIso l h₀ hk₀ ψ).discs.glueC ((ofIso l h₀ hk₀ ψ).par (innerPar l c))
      (K T (⟨k, inner_agreesOn hk⟩, innerPar l c)) (K_agreesOn T hc)).Iso (𝒟.glueC c k hk),
      ∀ ζ, φ.φ ζ = unfreeze T c ζ := by
  obtain ⟨φ₁, h1⟩ := exists_iso_unfz T hc (k := k) (inner_agreesOn hk)
  obtain ⟨φ₂, h2⟩ := exists_innerIso hs hk
  exact ⟨φ₁.trans φ₂, fun ζ => (h2 _).trans (congrArg _ (h1 ζ))⟩

include hs hc in
/-- Outside of the discs the maps are the natural identification. -/
lemma unfreeze_proj {p : X.S} (hp : ∀ x, p ∉ 𝒟.cdisk x 1) :
    unfreeze T c ((ofIso l h₀ hk₀ ψ).discs.proj _ (ψ.φ (𝒟.proj c₀ p))) = 𝒟.proj c p := by
  have hin : ∀ c, p ∈ (inner 𝒟 l).dom c := fun c x _ h =>
    hp x (disk_subset_cdisk _ _ (inner_cdisk_subset x (cdisk_mono (c.norm_lt x).le h)))
  have hf : (ofIso l h₀ hk₀ ψ).Free p := fun x _ h => hp x (disk_subset_cdisk _ _ (inner_cdisk_subset x h))
  rw [← ofIso_q h₀ hk₀ ψ (hin _), unfreeze]
  exact (congrArg _ (unfz_proj_of_free T hc (hin _) hf)).trans (innerMap_proj hs (hin _))

lemma unfreeze_base (p : X.S) :
    unfreeze T c₀ ((ofIso l h₀ hk₀ ψ).discs.proj _ (ψ.φ (𝒟.proj c₀ p))) = 𝒟.proj c₀ p := by
  obtain ⟨s, h1, h2⟩ := (ofIso l h₀ hk₀ ψ).exists_q (ψ.φ (𝒟.proj c₀ p))
  have h3 := ofIso_q h₀ hk₀ ψ h1
  have h4 : 𝒟.proj c₀ s = 𝒟.proj c₀ p := ψ.φ.injective (h3.symm.trans h2)
  rw [← h2, unfreeze, ← h4]
  exact (congrArg _ (unfz_base T h1)).trans (innerMap_proj h₀ h1)

include hs hc in
/-- **The maps `Y_{d(l² c)} → S_c` form a core-smooth family** in the parameter `c`. -/
theorem coreSmoothAt_unfreeze : CoreSmoothAt (ofIso l h₀ hk₀ ψ).discs 𝒟
    (Subtype.val : PlumbingPar X → X.nodes → ℂ) (fun c => (ofIso l h₀ hk₀ ψ).par (innerPar l c)) id
    (unfreeze T) c := by
  have hθ : ContinuousAt (Subtype.val : PlumbingPar X → X.nodes → ℂ) c := continuous_subtype_val.continuousAt
  have h1 := (coreSmoothAt_unfz T hc).pullback (s := innerPar l) (continuousAt_innerPar hs)
  have h2 : CoreSmoothAt (ofIso l h₀ hk₀ ψ).discs (inner 𝒟 l) (Subtype.val : PlumbingPar X → X.nodes → ℂ)
      (fun c => (ofIso l h₀ hk₀ ψ).par (innerPar l c)) (innerPar l) (fun c => unfz T (innerPar l c)) c := by
    refine h1.mono (τ := fun w e => (l.1 : ℂ) ^ 2 * w e)
      (contDiff_pi.2 fun e => contDiff_const.mul (contDiff_apply ℝ ℂ e)).contDiffAt ?_
    filter_upwards [isOpen_isShort.mem_nhds hs] with c' h' using funext fun e => innerPar_val h' e
  exact (coreSmoothAt_innerMap (𝒟 := 𝒟) (c := id) Subtype.val continuousAt_id hs).comp' h2 hθ

end Unfreeze

end FrozenBase

end GWMemoir.General
