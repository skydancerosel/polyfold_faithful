import GWMemoir.General.GoodParameters
import GWMemoir.General.GluedMapSymmetry

/-!
# The good uniformizing family of stable maps (Memoir (3.2), Definitions 3.9 and 3.11)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, pp. 66–70.

Let `D` be good data centred at the stable map `α = (S, j, M, D, u)`, with automorphism group `G`, and
`O` the set (3.1) of the triples `q = (a, v, η)` (`GoodData.params`).

* **`GoodData.fam`**: the stable map `α_q = (S_a, j(a, v), M_a, D_a, ⊕_a exp_u(η))`, (3.2);
  `GoodData.fam_u_eq`: its map is `exp_{⊕_a u}(⊕_a η)`; `GoodData.isoZero`: `α ≅ α_0`.
* **`GoodData.famIso`**: the isomorphism `α_q → α_{g ∗ q}` covering `g_a`, for `g ∈ G`;
  `GoodData.famIso_proj`: `[p] ↦ [g(p)]`; **`GoodData.famIso_one`**, **`GoodData.famIso_mul`**: its
  functoriality.
* **`GoodData.eq_of_fam_u_eq`**: `q = (a, v, η)` is determined by `(a, v)` and the map of `α_q`.
* **`GoodData.eq_smul_of_iso`** (end of the proofs of Propositions 3.10 and 3.12): if an isomorphism
  `α_q → α_{q'}` is on the domains the canonical isomorphism `g_a : S_a → S_{g ∗ a}`, `g ∈ G`, then
  `q' = g ∗ q`, and it is `famIso`.
* **`GoodData.exists_canonical_of_iso`**: an isomorphism `α_q → α_{q'}` which maps the points `Σ_a` onto
  the points `Σ_{a'}` is on the domains the canonical isomorphism of an element `h` of `G^*`; if
  `h ∈ G`, then `q' = h ∗ q`.

For closed surfaces without marked points, the additivity of the genus of gluings to a torus is the
hypothesis `TorusConstituents`, which is empty for `m ≥ 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable (D : GoodData α)

lemma ψ_eq : D.ψ = D.A.neckQ := funext fun x => (D.neckQ_eq x).symm

lemma isGluingData : D.𝒟.IsGluingData D.A where
  neck := D.neck_eq
  onto x := by rw [D.neckQ_eq]; exact D.T.target_univ _ (mem_image_of_mem _ (Or.inl x.2))

variable {D} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-! ## 1. The stable maps `α_q` -/

lemma par_mem (q : D.params o hβ) : D.surfPar q.1 ∈ D.family.O := ((D.mem_params_iff o hβ).1 q.2).1

lemma par_lt (q : D.params o hβ) : ‖(q.1.1 : α.dom.nodes → ℂ)‖ < HolAtlas.neckRadius D.σ :=
  ((D.mem_params_iff o hβ).1 q.2).2.1

lemma sec_mem_U (q : D.params o hβ) : D.incE q.1.2.2 ∈ D.U := ((D.mem_params_iff o hβ).1 q.2).2.2.1

lemma projSec_secOf (q : D.params o hβ) :
    HolAtlas.projSec D.A β q.1.1 (D.secOf q.1) = D.secOf q.1 :=
  ((D.mem_params_iff o hβ).1 q.2).2.2.2

/-- The gluing parameter `a` of `q = (a, v, η)`. -/
def gl (q : D.params o hβ) : GluingPar α.dom := ⟨q.1.1, (D.family.subset (par_mem q)).1⟩

/-- The parameter `(a, v)` as an element of the parameter set of the family of surfaces. -/
def base (q : D.params o hβ) : D.family.O := ⟨D.surfPar q.1, par_mem q⟩

/-- The structure `j(v)` of `q = (a, v, η)`. -/
def str (q : D.params o hβ) : AlmostComplexStructure E2 α.dom.S := D.family.𝔡.j q.1.2.1

lemma small_secOf (q : D.params o hβ) : D.𝒟.SmallOnDisks D.L D.ψ α.u (D.secOf q.1) :=
  D.small _ (sec_mem_U q)

lemma inDomain_secOf (q : D.params o hβ) : InDomain D.L α.u (D.secOf q.1) :=
  D.inDomain _ (sec_mem_U q)

lemma agreesOn_str (q : D.params o hβ) : D.𝒟.AgreesOn (str q) := D.family.agreesOn (base q)

/-- The conditions for the gluing hold on `O`. -/
theorem glueAdmissible (q : D.params o hβ) :
    GlueAdmissible α D.𝒟 D.L D.ψ (gl q).toPlumbing (str q) (D.secOf q.1) where
  long := longNecks_toPlumbing _
  agrees := agreesOn_str q
  orient := D.orient _ (D.family.v_mem (base q))
  sec := D.centre.secClass_sec _
  matching := D.isMatching_sec _
  inDomain := inDomain_secOf q
  small := small_secOf q

variable (hT : SmallDiskStructure.TorusConstituents α.dom)

/-- **Memoir (3.2): the stable map `α_{(a, v, η)} = (S_a, j(a, v), M_a, D_a, ⊕_a exp_u(η))`.** -/
def fam (q : D.params o hβ) : StableMap om m 3 (δ 0) :=
  gluedStableMap D.centre.pos (D.centre.lt 0) hβ hT (glueAdmissible q)

/-- The domain is `(S_a, j(a, v), M_a, D_a)`. -/
lemma fam_dom (q : D.params o hβ) :
    (fam hT q).dom = D.𝒟.glueC (gl q).toPlumbing (str q) (agreesOn_str q) := rfl

lemma fam_u (q : D.params o hβ) (ζ : D.𝒟.Glued (gl q).toPlumbing) : (fam hT q).u ζ =
    D.𝒟.gluedMap (gl q).toPlumbing β D.ψ (expMap D.L α.u (D.secOf q.1)) ζ := rfl

/-- **The map of `α_q` is `exp_{⊕_a u}(⊕_a η)`.** -/
theorem fam_u_eq (q : D.params o hβ) (ζ : D.𝒟.Glued (gl q).toPlumbing) : (fam hT q).u ζ =
    D.L.ex ⟨D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ α.u ζ,
      D.𝒟.glueSection (E := E) D.A β (gl q) (D.secOf q.1) ζ⟩ := by
  rw [fam_u, D.ψ_eq]
  exact SmallDiskStructure.gluedMap_expMap_eq D.isGluingData hβ α.continuous (D.isContSection_sec _)
    (D.isMatching_sec _) (D.ψ_eq ▸ small_secOf q) ζ

/-! ## 2. The isomorphisms `α_q → α_{g ∗ q}` -/

/-- The class of the point `p ∈ S°` in `S_a`. -/
def pr (q : D.params o hβ) (p : α.dom.S) : (fam hT q).dom.S := D.𝒟.proj (gl q).toPlumbing p

variable (g : StableMap.Iso α α) {q q' q'' : D.params o hβ}

lemma transports_gl (h : q' = g • q) :
    Transports g.φ D.𝒟 D.𝒟 (gl q).toPlumbing (gl q').toPlumbing := by
  subst h
  have e : gl (g • q) = (gl q).map (D.mapsDisks g) := rfl
  rw [e, GluingPar.map_toPlumbing]
  exact transports_map _ _

lemma isHolo_str (h : q' = g • q) : IsHolo g.φ (str q) (str q') := by
  subst h; exact D.family.𝔡.symmetric (D.incl g) _ (D.family.v_mem (base q))

lemma secOf_smul_apply (h : q' = g • q) (z : α.dom.S) :
    (D.secOf q'.1 (g.φ.φ z) : E) = D.secOf q.1 z := by
  subst h; exact D.secOf_act_apply g q.1 z

lemma expMap_smul (h : q' = g • q) (z : α.dom.S) :
    expMap D.L α.u (D.secOf q'.1) (g.φ.φ z) = expMap D.L α.u (D.secOf q.1) z := by
  have e : (vecAt α.u (D.secOf q'.1) (g.φ.φ z) : TangentBundle 𝓘(ℝ, E) Q) =
      vecAt α.u (D.secOf q.1) z :=
    Bundle.TotalSpace.ext (g.comm z) (heq_of_eq (secOf_smul_apply g h z))
  rw [expMap, expMap, e]

/-- **The isomorphism `α_q → α_{g ∗ q}` covering `g_a : S_a → S_{g ∗ a}`.** -/
def famIso (h : q' = g • q) : StableMap.Iso (fam hT q) (fam hT q') where
  φ := glueCIso (agreesOn_str q) (agreesOn_str q') (D.mapsDisks g) (transports_gl g h)
    (isHolo_str g h)
  comm ζ := SmallDiskStructure.gluedMap_glueCIso (D.mapsDisks g) (transports_gl g h)
    (isHolo_str g h) hβ (SmallDiskStructure.glueCharts_expMap (small_secOf q))
    (SmallDiskStructure.glueCharts_expMap (small_secOf q')) (expMap_smul g h)
    (fun x => by rw [GoodDiscs.ψ, GoodDiscs.ψ, nodalMap_coe, g.comm]) ζ

/-- `g_a[p] = [g(p)]`. -/
theorem famIso_proj (h : q' = g • q) {p : α.dom.S} (hp : p ∈ D.𝒟.dom (gl q).toPlumbing) :
    (famIso hT g h).φ.φ (pr hT q p) = pr hT q' (g.φ.φ p) :=
  glueCIso_proj (D.mapsDisks g) (transports_gl g h) (isHolo_str g h) hp

lemma exists_pr (ζ : (fam hT q).dom.S) : ∃ p ∈ D.𝒟.dom (gl q).toPlumbing, pr hT q p = ζ :=
  GluingRel.exists_rep (G := D.𝒟.plumb (gl q).toPlumbing) ζ

/-- **Functoriality**: the unit acts by the identity. -/
theorem famIso_one (h : q = (1 : StableMap.Iso α α) • q) (ζ : (fam hT q).dom.S) :
    (famIso hT 1 h).φ.φ ζ = ζ := by
  obtain ⟨p, hp, rfl⟩ := exists_pr hT ζ
  exact famIso_proj hT 1 h hp

/-- **Functoriality**: `(f g)_a = f_{g ∗ a} ∘ g_a`. -/
theorem famIso_mul (f : StableMap.Iso α α) (h : q' = g • q) (h' : q'' = f • q')
    (h'' : q'' = (f * g) • q) (ζ : (fam hT q).dom.S) :
    (famIso hT (f * g) h'').φ.φ ζ = (famIso hT f h').φ.φ ((famIso hT g h).φ.φ ζ) := by
  obtain ⟨p, hp, rfl⟩ := exists_pr hT ζ
  rw [famIso_proj hT _ h'' hp, famIso_proj hT g h hp, famIso_proj hT f h'
    (((transports_gl g h).mem_dom_iff (D.mapsDisks g) p).2 hp)]
  rfl

variable (D o hβ) in
/-- The parameter `(0, 0, 0)`. -/
def zeroPar : D.params o hβ := ⟨0, D.zero_mem_params o hβ⟩

lemma secOf_zero : D.secOf 0 = 0 := by
  change D.centre.sec (D.incE 0) = 0
  rw [map_zero, map_zero]

/-- **`α ≅ α_{(0, 0, 0)}`**, by the projection. -/
def isoZero : StableMap.Iso α (fam hT (zeroPar D o hβ)) where
  φ := ⟨(D.family.isoZero .exponential).1.φ, (D.family.isoZero .exponential).1.holo,
    fun _ => rfl, (D.family.isoZero .exponential).1.nodes⟩
  comm p := by
    have h1 : ∀ x, (gl (zeroPar D o hβ)).toPlumbing.at' x = 0 := fun x =>
      ((gl (zeroPar D o hβ)).toPlumbing_at_eq_zero).2 rfl
    refine (SmallDiskStructure.gluedMap_expMap_core (p := p) hβ (small_secOf (zeroPar D o hβ))
      fun x h => absurd (h1 x) h).trans ?_
    have e : D.secOf (zeroPar D o hβ).1 = 0 := secOf_zero
    rw [e, expMap_zero]

/-! ## 3. Uniqueness -/

/-- **`q = (a, v, η)` is determined by `(a, v)` and by the map of `α_q`.** -/
theorem eq_of_fam_u_eq (h : D.surfPar q'.1 = D.surfPar q.1)
    (hu : ∀ p ∈ D.𝒟.dom (gl q).toPlumbing, (fam hT q').u (pr hT q' p) = (fam hT q).u (pr hT q p)) :
    q' = q := by
  have ha : gl q' = gl q := Subtype.ext (congrArg (fun b : D.family.Param => b.1) h)
  refine Subtype.ext (D.ext_par h ?_)
  have hs := HolAtlas.smallFor_of_lt (par_lt q)
  have hp' : HolAtlas.projSec D.A β (gl q).1 (D.secOf q'.1) = D.secOf q'.1 := by
    rw [← ha]; exact projSec_secOf q'
  refine SmallDiskStructure.eq_of_gluedMap_expMap_eq (a := gl q) D.isGluingData hβ α.continuous
    D.deep hs α.matching ⟨D.isContSection_sec _, D.isMatching_sec _, hp'⟩
    ⟨D.isContSection_sec _, D.isMatching_sec _, projSec_secOf q⟩ (inDomain_secOf q')
    (inDomain_secOf q) (D.ψ_eq ▸ small_secOf q') (D.ψ_eq ▸ small_secOf q) fun ζ => ?_
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := D.𝒟.plumb (gl q).toPlumbing) ζ
  have e : D.𝒟.gluedMap (gl q').toPlumbing β D.ψ (expMap D.L α.u (D.secOf q'.1))
      (D.𝒟.proj (gl q').toPlumbing p) = D.𝒟.gluedMap (gl q).toPlumbing β D.ψ
        (expMap D.L α.u (D.secOf q.1)) (D.𝒟.proj (gl q).toPlumbing p) := hu p hp
  rw [ha, D.ψ_eq] at e
  exact e

/-- **The end of the proofs of Propositions 3.10 and 3.12**: an isomorphism `Φ : α_q → α_{q'}` which on
the domains is the canonical isomorphism `g_a` of an element `g ∈ G`, so that `(a', v') = g ∗ (a, v)`
and `Φ[p] = [g(p)]`, exists only for `q' = g ∗ q`. -/
theorem eq_smul_of_iso (hb : D.surfPar q'.1 = D.family.act (D.incl g) (D.surfPar q.1))
    (Φ : StableMap.Iso (fam hT q) (fam hT q'))
    (hΦ : ∀ p ∈ D.𝒟.dom (gl q).toPlumbing, Φ.φ.φ (pr hT q p) = pr hT q' (g.φ.φ p)) :
    q' = g • q := by
  refine eq_of_fam_u_eq hT hb fun p hp => ?_
  obtain ⟨p₀, rfl⟩ : ∃ p₀, g.φ.φ p₀ = p := ⟨g.φ.symm.φ p, g.φ.apply_symm_apply p⟩
  have hp₀ : p₀ ∈ D.𝒟.dom (gl q).toPlumbing :=
    ((transports_gl g (rfl : g • q = g • q)).mem_dom_iff (D.mapsDisks g) p₀).1 hp
  rw [← hΦ p₀ hp₀, Φ.comm, ← famIso_proj hT g rfl hp₀]
  exact ((famIso hT g rfl).comm _).symm

/-- Such an isomorphism is the canonical one. -/
theorem iso_eq_famIso (h : q' = g • q) (Φ : StableMap.Iso (fam hT q) (fam hT q'))
    (hΦ : ∀ p ∈ D.𝒟.dom (gl q).toPlumbing, Φ.φ.φ (pr hT q p) = pr hT q' (g.φ.φ p))
    (ζ : (fam hT q).dom.S) : Φ.φ.φ ζ = (famIso hT g h).φ.φ ζ := by
  obtain ⟨p, hp, rfl⟩ := exists_pr hT ζ
  rw [hΦ p hp, famIso_proj hT g h hp]

/-! ## 4. Isomorphisms which respect the stabilization -/

/-- An isomorphism `α_q → α_{q'}` which maps `Σ_a` onto `Σ_{a'}`, as an isomorphism of the stable
surfaces `(S_a, j(a, v), (M ∪ Σ)_a, D_a)`. -/
def isoSurf (Φ : StableMap.Iso (fam hT q) (fam hT q'))
    (hS : Φ.φ.φ '' (pr hT q '' D.stabSet) = pr hT q' '' D.stabSet) :
    MarkedSurface.Iso (D.family.surf .exponential (base q)) (D.family.surf .exponential (base q')) :=
  ⟨⟨Φ.φ.φ, Φ.φ.holo, fun i => i.elim0, Φ.φ.nodes⟩, fun _ => by
    change Φ.φ.φ '' (pr hT q '' (range α.dom.marked ∪ D.stabSet)) =
      pr hT q' '' (range α.dom.marked ∪ D.stabSet)
    rw [image_union, image_union, image_union, hS]
    congr 1
    rw [← range_comp, ← range_comp, ← range_comp]
    exact congrArg range (funext fun i => Φ.φ.marked i)⟩

/-- **The isomorphisms which respect the stabilization** are, on the domains, the canonical isomorphisms
of the elements of `G^*`, since the family of surfaces is uniformizing; and if the element belongs to
`G`, then `q' = g ∗ q`. -/
theorem exists_canonical_of_iso (Φ : StableMap.Iso (fam hT q) (fam hT q'))
    (hS : Φ.φ.φ '' (pr hT q '' D.stabSet) = pr hT q' '' D.stabSet) :
    ∃ h : (stabSurface α D.stabSet).Aut, D.surfPar q'.1 = D.family.act h (D.surfPar q.1) ∧
      (∀ p ∈ D.𝒟.dom (gl q).toPlumbing, Φ.φ.φ (pr hT q p) = pr hT q' (h.1.φ p)) ∧
      ∀ g : StableMap.Iso α α, D.incl g = h → q' = g • q := by
  obtain ⟨h, h1, h2⟩ := D.uniformizing.iso (base q) (base q') (isoSurf hT Φ hS)
  have h1' : D.surfPar q'.1 = D.family.act h (D.surfPar q.1) := congrArg Subtype.val h1
  refine ⟨h, h1', h2, fun g hg => ?_⟩
  subst hg
  exact eq_smul_of_iso hT g h1' Φ h2

end GoodData

end GWMemoir.General
