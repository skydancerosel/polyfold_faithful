import GWMemoir.General.DomainFamilyFrozenDiscs
import GWMemoir.General.DeformationComplexFamily
import GWMemoir.General.DomainFamilyGluedIsomorphisms

/-!
# Freezing the necks

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 19–20.

Let `Y ≅ (S_{c₀}, k₀)`.  For `(k, c)` near `(k₀, c₀)` the surface `(S_c, k)` is isomorphic to the surface
which is glued from `Y`, with a structure `K(k, c)`, at the nodal pairs with `c₀ = 0` only.

## Main results

* `FrozenBase.K`: the structures `K(k, c)` on `Y`; `FrozenBase.K_base`, `FrozenBase.K_agreesOn`,
  **`FrozenBase.continuousAt_K`**, **`FrozenBase.smoothJ_K`**.
* `FrozenBase.fz`: the maps `S_c → Y_{d(c)}`; `FrozenBase.fz_proj`, **`FrozenBase.exists_iso_fz`**,
  **`FrozenBase.coreSmoothAt_fz`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

section Proj

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X}
  {k : AlmostComplexStructure E2 X.S} {p : X.S}

lemma intertwines_proj (hk : 𝒟.AgreesOn k) (hp : p ∈ 𝒟.dom c) :
    Intertwines k (gluedJ (c := c) hk) (𝒟.proj c) p :=
  ⟨(𝒟.plumb c).dproj p, (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c) hp).hasMFDerivAt,
    fun v => proj_holo hk hp v⟩

lemma immersive_proj (hp : p ∈ 𝒟.dom c) : Immersive (𝒟.proj c) p :=
  ⟨(𝒟.plumb c).dproj p, (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c) hp).hasMFDerivAt,
    (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb c) hp).1⟩

end Proj

namespace FrozenBase

variable {m : ℕ} {X Y : NodalSurface m} {B : FrozenBase X Y} (T : TwistFamily B.𝒟 B.c₀)
  {c : PlumbingPar X} (hc : c.1 ∈ T.V) {p s : X.S} {k : AlmostComplexStructure E2 X.S} (hk : B.𝒟.AgreesOn k)

lemma eventually_contMDiffAt_sec (hp : p ∈ B.𝒟.dom B.c₀) :
    ∀ᶠ y in 𝓝 (B.q p), ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (B.sec hp) y := by
  have h1 : ∀ᶠ ζ in 𝓝 (B.ψ.φ.symm (B.q p)), ζ ∈ (GluingRel.loc (G := B.𝒟.plumb B.c₀) hp).target := by
    rw [q, B.ψ.φ.symm_apply_apply]
    exact (GluingRel.loc (G := B.𝒟.plumb B.c₀) hp).open_target.mem_nhds
      ((GluingRel.loc (G := B.𝒟.plumb B.c₀) hp).map_source (GluingRel.mem_loc_source hp))
  filter_upwards [B.ψ.φ.symm.continuous.continuousAt.eventually h1] with y hy
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) y (GluingRel.contMDiffAt_symm (GluingRel.coe_loc hp)
    (GluingRel.loc_source_subset hp) hy) B.ψ.φ.symm.contMDiffAt

/-! ### The structures on `Y` -/

include T in
lemma mem_dom_frozen (h : p ∈ B.𝒟.dom c) : p ∈ B.𝒟.dom (B.c₀.frozen c) := fun x hx => by
  have h0 : B.c₀.at' x ≠ 0 := fun h0 => hx (PlumbingPar.frozen_of_eq h0)
  rw [PlumbingPar.frozen_of_ne h0] at hx ⊢
  exact h x hx

include hc in
lemma apply_mem_dom_frozen : T.Φ c.1 p ∈ B.𝒟.dom (B.c₀.frozen c) ↔ p ∈ B.𝒟.dom B.c₀ := (T.carries hc).dom p

include hc in
lemma symm_mem_dom (h : p ∈ B.𝒟.dom c) : (T.Φ c.1).symm p ∈ B.𝒟.dom B.c₀ := by
  rw [← apply_mem_dom_frozen T hc, (T.Φ c.1).apply_symm_apply]; exact mem_dom_frozen T h

/-- The diffeomorphism of `Y` with the glued surface where only the frozen pairs are glued. -/
def toFrozen : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) Y.S (B.𝒟.Glued (B.c₀.frozen c)) ∞ :=
  B.ψ.φ.symm.trans (T.carries hc).diffeo

lemma toFrozen_apply {y : Y.S} (hp : p ∈ B.𝒟.dom B.c₀) (h : B.𝒟.proj B.c₀ p = B.ψ.φ.symm y) :
    toFrozen T hc y = B.𝒟.proj (B.c₀.frozen c) (T.Φ c.1 p) := by
  change (T.carries hc).diffeo (B.ψ.φ.symm y) = _
  rw [← h]
  exact GluingRel.Carries.diffeo_proj (T.carries hc) hp

lemma toFrozen_q (hp : p ∈ B.𝒟.dom B.c₀) :
    toFrozen T hc (B.q p) = B.𝒟.proj (B.c₀.frozen c) (T.Φ c.1 p) :=
  toFrozen_apply T hc hp (B.ψ.φ.symm_apply_apply _).symm

open Classical in
/-- **The structure `K(k, c)`** on `Y`. -/
def K (t : GluePar B.𝒟) : AlmostComplexStructure E2 Y.S :=
  if h : t.2.1 ∈ T.V then pushJ (toFrozen T h).symm (gluedJ t.1.2) else Y.j

lemma intertwines_toFrozen (y : Y.S) :
    Intertwines (K T (⟨k, hk⟩, c)) (gluedJ (c := B.c₀.frozen c) hk) (toFrozen T hc) y := by
  rw [K, dif_pos (show ((⟨k, hk⟩, c) : GluePar B.𝒟).2.1 ∈ T.V from hc)]
  exact intertwines_pull _ _ _

/-- The structure `K(k, c)` is `k` in the coordinates `Φ_c ∘ sec`. -/
lemma eventually_intertwines_sec (hp : p ∈ B.𝒟.dom B.c₀) : ∀ᶠ y in 𝓝 (B.q p), ∀ t : GluePar B.𝒟,
    t.2.1 ∈ T.V → Intertwines (K T t) t.1.1 (fun y => T.Φ t.2.1 (B.sec hp y)) y := by
  filter_upwards [(eventually_sec hp).eventually_nhds, eventually_contMDiffAt_sec hp]
    with y h1 h2 t ht
  obtain ⟨⟨k, hk⟩, c⟩ := t
  have hd : T.Φ c.1 (B.sec hp y) ∈ B.𝒟.dom (B.c₀.frozen c) :=
    (apply_mem_dom_frozen T ht).2 h1.self_of_nhds.1
  refine Intertwines.cancel (χ := B.𝒟.proj (B.c₀.frozen c)) ?_ (intertwines_proj hk hd) (immersive_proj hd)
    ((T.Φ c.1).contMDiffAt.comp y h2 |>.mdifferentiableAt (by simp))
  refine (intertwines_toFrozen T ht hk y).congr ?_
  filter_upwards [h1] with y' h3
  exact (toFrozen_apply T ht h3.1 h3.2).symm

/-- `Y.j` is `k₀` in the coordinates `sec`. -/
lemma intertwines_sec_base (hp : p ∈ B.𝒟.dom B.c₀) : Intertwines Y.j B.k₀ (B.sec hp) (B.q p) := by
  have hd : B.sec hp (B.q p) ∈ B.𝒟.dom B.c₀ := (eventually_sec hp).self_of_nhds.1
  refine Intertwines.cancel (χ := B.𝒟.proj B.c₀) ?_ (intertwines_proj B.agrees hd) (immersive_proj hd)
    ((contMDiffAt_sec hp).mdifferentiableAt (by simp))
  have h1 : Intertwines Y.j (gluedJ (c := B.c₀) B.agrees) B.ψ.φ.symm (B.q p) :=
    ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B.ψ.φ.symm (B.q p),
      (B.ψ.φ.symm.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt,
      fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (B.ψ.symm.holo (B.q p))⟩
  exact h1.congr ((eventually_sec hp).mono fun y hy => hy.2)

lemma immersive_sec (hp : p ∈ B.𝒟.dom B.c₀) : Immersive (B.sec hp) (B.q p) := by
  refine Immersive.of_comp (χ := B.q) ((contMDiffAt_sec hp).mdifferentiableAt (by simp)) ?_ ?_
  · rw [sec_q]; exact (contMDiffAt_q hp).mdifferentiableAt (by simp)
  · exact immersive_id.congr (eventually_q_sec hp)

lemma immersive_twist_sec (hp : p ∈ B.𝒟.dom B.c₀) (w : X.nodes → ℂ) :
    Immersive (fun y => T.Φ w (B.sec hp y)) (B.q p) :=
  Immersive.comp (immersive_diffeo _) (immersive_sec hp)

/-- The structure `K(k₀, c₀)` is the structure of `Y`. -/
theorem K_base : K T (⟨B.k₀, B.agrees⟩, B.c₀) = Y.j := by
  refine acs_ext fun y => ?_
  obtain ⟨p, hp, rfl⟩ := B.exists_q y
  have h1 := (eventually_intertwines_sec T hp).self_of_nhds (⟨B.k₀, B.agrees⟩, B.c₀) T.mem
  have h2 : Intertwines (K T (⟨B.k₀, B.agrees⟩, B.c₀)) B.k₀ (B.sec hp) (B.q p) :=
    h1.congr (Eventually.of_forall fun y => (T.base _).symm)
  exact h2.unique (intertwines_sec_base hp) (immersive_sec hp)

/-- The structure `K(k, c)` is the one of `Y` where `k = k₀`, outside of the frozen discs. -/
lemma K_eq_of_free {t : GluePar B.𝒟} (ht : t.2.1 ∈ T.V) (hp : B.Free p) (h : t.1.1.J p = B.k₀.J p) :
    (K T t).J (B.q p) = Y.j.J (B.q p) := by
  have h1 := (eventually_intertwines_sec T hp.mem_dom).self_of_nhds t ht
  have hs : ContinuousAt (B.sec hp.mem_dom) (B.q p) := (contMDiffAt_sec hp.mem_dom).continuousAt
  have h2 : Intertwines (K T t) t.1.1 (B.sec hp.mem_dom) (B.q p) := by
    refine h1.congr ?_
    have h3 : ∀ᶠ y in 𝓝 (B.q p), B.Free (B.sec hp.mem_dom y) :=
      hs.eventually (by rw [sec_q]; exact B.isOpen_free.mem_nhds hp)
    filter_upwards [h3] with y hy using (T.off _ _ hy).symm
  have h4 := intertwines_sec_base hp.mem_dom
  have h5 : Intertwines Y.j t.1.1 (B.sec hp.mem_dom) (B.q p) := h4.congr_target (by rw [sec_q]; exact h)
  exact h2.unique h5 (immersive_sec _)

/-- The structures are standard on the discs. -/
theorem K_agreesOn {t : GluePar B.𝒟} (ht : t.2.1 ∈ T.V) : B.discs.AgreesOn (K T t) := fun y z hz => by
  obtain ⟨p, hp, rfl⟩ := (mem_discs_cdisk le_rfl).1 hz
  exact K_eq_of_free T ht (free_of_mem_cdisk (B.up_eq_zero y) hp)
    ((t.1.2 _ p hp).trans (B.agrees _ p hp).symm)

/-- **The structures `K(k, c)` depend continuously on `(k, c)`.** -/
theorem continuousAt_K {t₀ : GluePar B.𝒟} (ht : t₀.2.1 ∈ T.V) : ContinuousAt (K T) t₀ := by
  refine continuousAt_of_intertwines (κ := fun t : GluePar B.𝒟 => t.1.1) (a := fun t => t.2.1)
    (P := X.nodes → ℂ) (continuous_subtype_val.comp continuous_fst).continuousAt
    (continuous_subtype_val.comp continuous_snd).continuousAt fun y₀ => ?_
  obtain ⟨p, hp, rfl⟩ := B.exists_q y₀
  refine ⟨fun z => T.Φ z.1 (B.sec hp z.2), ?_, immersive_twist_sec T hp _, ?_⟩
  · filter_upwards [(continuousAt_fst (p := (t₀.2.1, B.q p))).eventually (T.isOpen.mem_nhds ht),
      (continuousAt_snd (p := (t₀.2.1, B.q p))).eventually (eventually_contMDiffAt_sec hp)]
      with z h1 h2
    have a1 : ContMDiffAt (𝓘(ℝ, X.nodes → ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, X.nodes → ℂ) ∞
        (fun z : (X.nodes → ℂ) × Y.S => z.1) z := contMDiffAt_fst
    have a2 : ContMDiffAt (𝓘(ℝ, X.nodes → ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun z : (X.nodes → ℂ) × Y.S => z.2) z := contMDiffAt_snd
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, X.nodes → ℂ).prod 𝓘(ℝ, E2)) z
      (g := fun q : (X.nodes → ℂ) × X.S => T.Φ q.1 q.2) (f := fun z => (z.1, B.sec hp z.2))
      (T.smooth z.1 h1 _) (a1.prodMk
        (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) z (g := B.sec hp) (f := fun z => z.2) h2 a2))
  · have h3 : ContinuousAt (fun z : GluePar B.𝒟 × Y.S => z.1.2.1) (t₀, B.q p) := by fun_prop
    filter_upwards [h3.eventually (T.isOpen.mem_nhds ht),
      (continuousAt_snd (p := (t₀, B.q p))).eventually (eventually_intertwines_sec T hp)] with z h1 h2
    exact h2 z.1 h1

/-- **The structures `K(k, c)` are smooth along smooth families.** -/
theorem smoothJ_K {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {τ : W → GluePar B.𝒟} {w₀ : W}
    (ht : (τ w₀).2.1 ∈ T.V) (h1 : SmoothJ (fun w => (τ w).1.1) w₀)
    (h2 : ContDiffAt ℝ ∞ (fun w => (τ w).2.1) w₀) : SmoothJ (fun w => K T (τ w)) w₀ := by
  refine smoothJ_of_intertwines h1 fun y₀ => ?_
  obtain ⟨p, hp, rfl⟩ := B.exists_q y₀
  refine ⟨fun z => T.Φ (τ z.1).2.1 (B.sec hp z.2), ?_, immersive_twist_sec T hp _, ?_⟩
  · exact ContMDiffAt.comp (I' := 𝓘(ℝ, X.nodes → ℂ).prod 𝓘(ℝ, E2)) (w₀, B.q p)
      (g := fun q : (X.nodes → ℂ) × X.S => T.Φ q.1 q.2) (f := fun z : W × Y.S => ((τ z.1).2.1, B.sec hp z.2))
      (T.smooth _ ht _) ((ContMDiffAt.comp (I' := 𝓘(ℝ, W)) (w₀, B.q p) h2.contMDiffAt contMDiffAt_fst).prodMk
        (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (w₀, B.q p) (contMDiffAt_sec hp) contMDiffAt_snd))
  · have h3 : ContinuousAt (fun z : W × Y.S => (τ z.1).2.1) (w₀, B.q p) :=
      ContinuousAt.comp (g := fun w => (τ w).2.1) (f := Prod.fst) h2.continuousAt continuousAt_fst
    filter_upwards [h3.eventually (T.isOpen.mem_nhds ht),
      (continuousAt_snd (p := (w₀, B.q p))).eventually (eventually_intertwines_sec T hp)] with z h1 h2
    exact h2 _ h1

/-! ### The isomorphisms -/

/-- The map `S → Y_{d(c)}`. -/
def lz (c : PlumbingPar X) (p : X.S) : B.discs.Glued (B.par c) :=
  B.discs.proj (B.par c) (B.q ((T.Φ c.1).symm p))

/-- **The maps `S_c → Y_{d(c)}`.** -/
def fz (c : PlumbingPar X) : B.𝒟.Glued c → B.discs.Glued (B.par c) := (B.𝒟.plumb c).lift (lz T c)

/-- A point of a disc at an unfrozen pair is fixed by `Φ_c`. -/
lemma symm_mem_unfrozen {x : nodalPts X} (hx : B.c₀.at' x = 0) {r : ℝ} (hr : r ≤ 1) :
    (T.Φ c.1).symm p ∈ B.𝒟.cdisk x r ↔ p ∈ B.𝒟.cdisk x r := by
  constructor
  · intro h
    have h1 := T.off c.1 _ (free_of_mem_cdisk hx (cdisk_mono hr h))
    rw [(T.Φ c.1).apply_symm_apply] at h1
    rwa [h1]
  · intro h
    have h1 := T.off c.1 _ (free_of_mem_cdisk hx (cdisk_mono hr h))
    rwa [← h1, (T.Φ c.1).symm_apply_apply]

lemma symm_free (hp : B.Free p) : (T.Φ c.1).symm p = p := by
  conv_lhs => rw [← T.off c.1 p hp]
  exact (T.Φ c.1).symm_apply_apply p

include hc in
lemma q_symm_mem_dom (hp : p ∈ B.𝒟.dom c) : B.q ((T.Φ c.1).symm p) ∈ B.discs.dom (B.par c) := fun y h0 h => by
  rw [par_at] at h0 h
  have h1 := (q_mem_discs_cdisk (c.norm_lt _).le (symm_mem_dom T hc hp)).1 h
  exact hp _ h0 ((symm_mem_unfrozen T (B.up_eq_zero y) (c.norm_lt _).le).1 h1)

include hc in
lemma exists_lz (ζ : B.discs.Glued (B.par c)) : ∃ p ∈ B.𝒟.dom c, lz T c p = ζ := by
  obtain ⟨y, hy, rfl⟩ := GluingRel.exists_rep (G := B.discs.plumb (B.par c)) ζ
  obtain ⟨p, hp, rfl⟩ := B.exists_q y
  refine ⟨T.Φ c.1 p, fun x h0 h => ?_, by rw [lz, (T.Φ c.1).symm_apply_apply]⟩
  by_cases hx : B.c₀.at' x = 0
  · obtain ⟨y, rfl⟩ := exists_eq_up hx
    have h1 := (symm_mem_unfrozen T (p := T.Φ c.1 p) (c := c) hx (c.norm_lt _).le).2 h
    rw [(T.Φ c.1).symm_apply_apply] at h1
    refine hy y (by rwa [par_at]) ?_
    rw [par_at]
    exact (q_mem_discs_cdisk (c.norm_lt _).le hp).2 h1
  · have h1 := (apply_mem_dom_frozen T hc).2 hp x (by rwa [PlumbingPar.frozen_of_ne hx])
    rw [PlumbingPar.frozen_of_ne hx] at h1
    exact h1 h

include hc in
lemma lz_eq_iff (hp : p ∈ B.𝒟.dom c) (hs : s ∈ B.𝒟.dom c) :
    lz T c p = lz T c s ↔ p = s ∨ ∃ x, B.𝒟.RelAt c x p s := by
  have hp' := symm_mem_dom T hc hp
  have hs' := symm_mem_dom T hc hs
  have e1 : ∀ x, B.c₀.at' x = 0 → ∀ p s : X.S, B.𝒟.RelAt c x ((T.Φ c.1).symm p) ((T.Φ c.1).symm s) ↔
      B.𝒟.RelAt c x p s := fun x hx p s => by
    have hx' : B.c₀.at' (partner x) = 0 := by rwa [B.c₀.at_partner]
    constructor
    · intro h
      have a1 := T.off c.1 _ (free_of_mem_cdisk hx (disk_subset_cdisk _ _ h.2.1))
      have a2 := T.off c.1 _ (free_of_mem_cdisk hx' (disk_subset_cdisk _ _ h.2.2.1))
      rw [(T.Φ c.1).apply_symm_apply] at a1 a2
      rwa [← a1, ← a2] at h
    · intro h
      rwa [symm_free T (free_of_mem_cdisk hx (disk_subset_cdisk _ _ h.2.1)),
        symm_free T (free_of_mem_cdisk hx' (disk_subset_cdisk _ _ h.2.2.1))]
  have e2 : ∀ x, B.c₀.at' x ≠ 0 → (B.𝒟.RelAt B.c₀ x ((T.Φ c.1).symm p) ((T.Φ c.1).symm s) ↔
      B.𝒟.RelAt c x p s) := fun x hx => by
    rw [← TwistFamily.relAt_iff hc hx, (T.Φ c.1).apply_symm_apply, (T.Φ c.1).apply_symm_apply]
  refine (proj_eq_iff (q_symm_mem_dom T hc hp) (q_symm_mem_dom T hc hs)).trans ?_
  rw [q_eq_iff hp' hs', show (T.Φ c.1).symm p = (T.Φ c.1).symm s ↔ p = s from (T.Φ c.1).symm.injective.eq_iff]
  constructor
  · rintro ((h | ⟨x, h⟩) | ⟨y, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, (e2 x h.1).1 h⟩
    · exact Or.inr ⟨B.up y, (e1 _ (B.up_eq_zero y) _ _).1 ((par_relAt hp' hs').1 h)⟩
  · rintro (h | ⟨x, h⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hx : B.c₀.at' x = 0
      · obtain ⟨y, rfl⟩ := exists_eq_up hx
        exact Or.inr ⟨y, (par_relAt hp' hs').2 ((e1 _ hx _ _).2 h)⟩
      · exact Or.inl (Or.inr ⟨x, (e2 x hx).2 h⟩)

include hc in
lemma fz_proj (hp : p ∈ B.𝒟.dom c) :
    fz T c (B.𝒟.proj c p) = B.discs.proj (B.par c) (B.q ((T.Φ c.1).symm p)) :=
  GluingRel.lift_proj (G := B.𝒟.plumb c) (fun a b h => (lz_eq_iff T hc
    ((B.𝒟.plumb c).mem_dom h) ((B.𝒟.plumb c).mem_dom_right h)).2 (Or.inr h)) hp

include hc in
/-- Outside of the frozen discs the maps are induced by the projection `S° → Y`. -/
lemma fz_proj_of_free (hp : p ∈ B.𝒟.dom c) (h : B.Free p) :
    fz T c (B.𝒟.proj c p) = B.discs.proj (B.par c) (B.q p) := by
  rw [fz_proj T hc hp, symm_free T h]

lemma fz_base (hp : p ∈ B.𝒟.dom B.c₀) :
    fz T B.c₀ (B.𝒟.proj B.c₀ p) = B.discs.proj (B.par B.c₀) (B.q p) := by
  rw [fz_proj T T.mem hp]
  congr 2
  conv_lhs => rw [← T.base p]
  exact (T.Φ B.c₀.1).symm_apply_apply p

include hc in
lemma contMDiffAt_symm_twist (y : X.S) : ContMDiffAt (𝓘(ℝ, X.nodes → ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
    (fun z : (X.nodes → ℂ) × X.S => (T.Φ z.1).symm z.2) (c.1, y) :=
  contMDiffAt_symm_family (T.smooth _ hc) y

include hc in
/-- The projection of `S` to `Y`, twisted, is holomorphic. -/
lemma intertwines_q_symm (hp : (T.Φ c.1).symm p ∈ B.𝒟.dom B.c₀) :
    Intertwines k (K T (⟨k, hk⟩, c)) (fun p => B.q ((T.Φ c.1).symm p)) p := by
  have hd : p ∈ B.𝒟.dom (B.c₀.frozen c) := by
    rw [← apply_mem_dom_frozen T hc, (T.Φ c.1).apply_symm_apply] at hp; exact hp
  refine Intertwines.cancel (χ := toFrozen T hc) ?_ (intertwines_toFrozen T hc hk _) (immersive_diffeo _)
    (((contMDiffAt_q hp).comp p (T.Φ c.1).symm.contMDiffAt).mdifferentiableAt (by simp))
  refine (intertwines_proj hk hd).congr ?_
  filter_upwards [(T.Φ c.1).symm.continuous.continuousAt.eventually
    ((SmallDiskStructure.isOpen_dom (𝒟 := B.𝒟) (c := B.c₀)).mem_nhds hp)] with s hs
  rw [toFrozen_q T hc hs, (T.Φ c.1).apply_symm_apply]

/-- **The surface `(S_c, k)` is glued from `(Y, K(k, c))`** at the nodal pairs which are not frozen. -/
theorem exists_iso_fz : ∃ φ : (B.𝒟.glueC c k hk).Iso (B.discs.glueC (B.par c) (K T (⟨k, hk⟩, c))
    (K_agreesOn T hc)), ∀ ζ, φ.φ ζ = fz T c ζ := by
  have hmarked : ∀ i, lz T c (X.marked i) = B.discs.proj (B.par c) (Y.marked i) := fun i => by
    rw [lz, symm_free T (free_marked i), q_marked]
  have hnod : ∀ y : nodalPts Y, lz T c (B.up y).1 = B.discs.proj (B.par c) y.1 := fun y => by
    rw [lz, symm_free T (free_nodal (B.up_eq_zero y)), q_up]
  obtain ⟨φ, hφ⟩ := exists_gluedIso (Y := B.discs.glueC (B.par c) (K T (⟨k, hk⟩, c)) (K_agreesOn T hc)) hk
    (P := lz T c) (fun p hp => by
      have h1 := q_symm_mem_dom T hc hp
      have h2 := symm_mem_dom T hc hp
      have h3 : ContinuousAt (fun p => B.q ((T.Φ c.1).symm p)) p :=
        ((contMDiffAt_q h2).comp p (T.Φ c.1).symm.contMDiffAt).continuousAt
      refine holMapAt_of_hasMFDerivAt ?_ ?_
      · exact ContinuousAt.comp (g := B.discs.proj (B.par c)) (f := fun p => B.q ((T.Φ c.1).symm p))
          (GluingRel.continuousAt_proj (G := B.discs.plumb (B.par c)) h1) h3
      · filter_upwards [(SmallDiskStructure.isOpen_dom (𝒟 := B.𝒟) (c := c)).mem_nhds hp] with s hs
        exact Intertwines.comp (χ := B.discs.proj (B.par c)) (θ := fun p => B.q ((T.Φ c.1).symm p))
          (intertwines_proj (K_agreesOn T (t := (⟨k, hk⟩, c)) hc) (q_symm_mem_dom T hc hs))
          (intertwines_q_symm T hc hk (symm_mem_dom T hc hs)))
    (exists_lz T hc) (fun p hp s hs => lz_eq_iff T hc hp hs) hmarked (fun e => by
      change (∃ y : nodalPts Y, (B.par c).at' y = 0 ∧ e = s(B.discs.proj (B.par c) y.1,
        B.discs.proj (B.par c) (partner y).1)) ↔ _
      constructor
      · rintro ⟨y, h0, rfl⟩
        rw [par_at] at h0
        exact ⟨B.up y, h0, by rw [← up_partner, hnod, hnod]⟩
      · rintro ⟨x, h0, rfl⟩
        have hx : B.c₀.at' x = 0 := by_contra fun hx => T.ne _ hc x hx h0
        obtain ⟨y, rfl⟩ := exists_eq_up hx
        exact ⟨y, by rwa [par_at], by rw [← up_partner, hnod, hnod]⟩)
  refine ⟨φ, fun ζ => ?_⟩
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := B.𝒟.plumb c) ζ
  exact (hφ p hp).trans (fz_proj T hc hp).symm

include hc in
/-- **The maps `S_c → Y_{d(c)}` form a core-smooth family** in the parameter `c`. -/
theorem coreSmoothAt_fz : CoreSmoothAt B.𝒟 B.discs (Subtype.val : PlumbingPar X → X.nodes → ℂ) id B.par
    (fz T) c := by
  intro p₀ hp hn
  have h2 := symm_mem_dom T hc hp
  refine ⟨fun z => B.q ((T.Φ z.1).symm z.2), ?_, fun h => hn ?_, ?_⟩
  · exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (c.1, p₀) (g := B.q)
      (f := fun z : (X.nodes → ℂ) × X.S => (T.Φ z.1).symm z.2) (contMDiffAt_q h2)
      (contMDiffAt_symm_twist T hc p₀)
  · set y : nodalPts Y := ⟨_, h⟩ with hy
    have h3 : (T.Φ c.1).symm p₀ = (B.up y).1 :=
      eq_of_q_eq h2 (free_nodal (B.up_eq_zero y)) (by rw [q_up])
    replace h3 := congrArg (T.Φ c.1) h3
    rw [(T.Φ c.1).apply_symm_apply] at h3
    rw [h3, T.off c.1 _ (free_nodal (B.up_eq_zero y))]
    exact (B.up y).2
  · have h3 : ContinuousAt (fun z : PlumbingPar X × X.S => z.1.1) (c, p₀) := by fun_prop
    filter_upwards [h3.eventually (T.isOpen.mem_nhds hc), eventually_mem_dom hp hn] with z h4 h5
    exact ⟨q_symm_mem_dom T h4 h5, (fz_proj T h4 h5).symm⟩

end FrozenBase

end GWMemoir.General
