import GWMemoir.Torus4GlobT3
import GWMemoir.Torus4NodeFibRepSa
import GWMemoir.SaCoreShrink

/-!
# Nodal charts of `Z_{0,4}(T^{2n})` on one common atlas

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the section spaces of
p. 66 at the nodal constant map) and §3.3, for the nodal charts of `GWMemoir.Torus4Glob`.

The nodal chart at `q ∈ T^{2n}` reads its sections in an atlas `A` of `S² ⊔ S²` along the constant
map `u ≡ φ_q(q)` into `E`.  Along a constant map into `E` the tangent coordinate changes are the
identity, so the atlas uses the value of `u` only through the conditions that its points lie in
the sources of the charts of `E`, which are all of `E`.  An atlas at one constant is therefore an
atlas at every constant, with the same discs, necks and gluing data (`SectionAtlas.t4zRe`,
`GlueDataN.t4zRe`, `GlueCharts.t4zRe`), and the nodal chart data at one point can be moved to
every point of `T^{2n}` (`T4gNode.t4zMove`).

A family of nodal charts on **one common atlas** (`t4zFam c₀ qs`) has the same block space at
every `q_j`, the same sections represented by the same blocks (`t4z_isRep_iff`), the same section
space (`t4z_sectionSpace_eq`), and the section spaces `H^{3,δ₀}_c` at two points are identified
by the identity of the blocks, an sc-operator (`t4zSubOp`).  These are the identifications used
for the transitions between two nodal charts of one splitting (`GWMemoir.Torus4GlobZ2`).

* `SectionAtlas.t4zRe`, `GlueDataN.t4zRe`, `GlueCharts.t4zRe`, **`T4gNode.t4zMove`**, `t4zFam`,
  **`t4z_exists_fam`**: for every finite family of points there is a common-atlas family at them.
* `t4z_isRep_iff`, `t4z_sectionsSub_eq`, **`t4z_sectionSpace_eq`**, `t4zSubOp`.
* **`t4z_eq_of_isRep`**: a continuous section along a constant map is determined by its blocks.
* `t4z_cstScN_smooth`: the constant sections are smooth points of `H^{3,δ₀}_c`.
* **`t4z_lattice`**, `t4z_close`: two maps `π ∘ (c₁ + f)`, `π ∘ (c₂ + g)` into `T^{2n}` with
  `f`, `g` in balls of radius `1/4` agree only if `g = f + e` for a constant `e` with
  `π(c₂ + e) = π(c₁)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Moving an atlas along the constants -/

section Move

/-- **An atlas along `u ≡ c` is an atlas along `u ≡ c'`**: the same discs and necks. -/
def SectionAtlas.t4zRe {m : ℕ} {X : NodalSurface m} {c : E}
    (A : SectionAtlas (E := E) X (fun _ => c)) (c' : E) :
    SectionAtlas (E := E) X (fun _ => c') where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart i p hp := ⟨(A.disc_chart i p hp).1, by simp⟩
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart j p hp := ⟨(A.neck_chart j p hp).1, by simp⟩
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover := A.cover

/-- The gluing data of the moved atlas: the same data. -/
def GlueDataN.t4zRe {m : ℕ} {X : NodalSurface m} {c : E}
    {A : SectionAtlas (E := E) X (fun _ => c)} (G : GlueDataN A) (c' : E) :
    GlueDataN (A.t4zRe c') := { G with }

theorem GlueCharts.t4zRe {m : ℕ} {X : NodalSurface m} {c : E}
    {A : SectionAtlas (E := E) X (fun _ => c)} (hG : GlueCharts A) (c' : E) :
    GlueCharts (A.t4zRe c') := { hG with }

variable (L : TorusLattice E)

/-- **The nodal chart data moved to the point `q`**: the same atlas, read at `φ_q(q)`. -/
def T4gNode.t4zMove (c : T4gNode L) (q : TorusQ L) : T4gNode L where
  q := q
  A := c.A.t4zRe (nodeQ_c q)
  hsm := c.hsm
  G := c.G.t4zRe (nodeQ_c q)
  hA := c.hA
  hG := c.hG.t4zRe (nodeQ_c q)
  h1 := c.h1

/-- **A family of nodal charts on one common atlas** at the points `q_j`. -/
def t4zFam (c₀ : T4gNode L) {N : ℕ} (qs : Fin N → TorusQ L) : Fin N → T4gNode L :=
  fun j => c₀.t4zMove L (qs j)

lemma t4zFam_q (c₀ : T4gNode L) {N : ℕ} (qs : Fin N → TorusQ L) (j : Fin N) :
    (t4zFam L c₀ qs j).q = qs j := rfl

/-- **Common-atlas families exist at every finite family of points.** -/
theorem t4z_exists_fam (J₀ : E →L[ℝ] E) (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) (q₀ : TorusQ L) :
    ∃ c₀ : T4gNode L, c₀.q = q₀ := by
  obtain ⟨c, hc⟩ := t4g_exists_nodes L J₀ hsq hskew (fun _ : Fin 1 => q₀)
  exact ⟨c 0, hc 0⟩

end Move

/-! ## 2. The representatives do not see the constant -/

section Rep

variable {m : ℕ} {X : NodalSurface m} {c : E} (A : SectionAtlas (E := E) X (fun _ => c))
  (c' : E) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma t4z_discRep (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (η : Section E X) :
    discRep (A.t4zRe c') i k η = discRep A i k η :=
  (nodeQ_discRep_const (A.t4zRe c') i k η).trans (nodeQ_discRep_const A i k η).symm

lemma t4z_neckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (η : Section E X) :
    neckRep (A.t4zRe c') j k η = neckRep A j k η :=
  (nodeQ_neckRep_const (A.t4zRe c') j k η).trans (nodeQ_neckRep_const A j k η).symm

/-- **The same blocks represent the same sections in the moved atlas.** -/
theorem t4z_isRep_iff {η : Section E X} {v : (blocks A δ h0 hmono) 0} :
    IsRep (A := A.t4zRe c') η v ↔ IsRep (A := A) η v := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i k => (t4z_discRep A c' i k η) ▸ h1 i k,
      fun j k => ⟨(h2 j k).1, (t4z_neckRep A c' j k η) ▸ (h2 j k).2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i k => (t4z_discRep A c' i k η).symm ▸ h1 i k,
      fun j k => ⟨(h2 j k).1, (t4z_neckRep A c' j k η).symm ▸ (h2 j k).2⟩⟩

theorem t4z_sectionsSub_eq :
    sectionsSub (A.t4zRe c') δ h0 hmono = sectionsSub A δ h0 hmono := by
  ext v
  constructor
  · rintro ⟨η, hc, hm, hr⟩
    exact ⟨η, (nodeQ_isContSection_const c η).2 ((nodeQ_isContSection_const c' η).1 hc), hm,
      (t4z_isRep_iff A c').1 hr⟩
  · rintro ⟨η, hc, hm, hr⟩
    exact ⟨η, (nodeQ_isContSection_const c' η).2 ((nodeQ_isContSection_const c η).1 hc), hm,
      (t4z_isRep_iff A c').2 hr⟩

/-- **The moved atlas has the same section space.** -/
theorem t4z_sectionSpace_eq :
    sectionSpace (A.t4zRe c') δ h0 hmono = sectionSpace A δ h0 hmono :=
  congrArg Submodule.topologicalClosure (t4z_sectionsSub_eq A c')

end Rep

/-! ## 3. The identity of the blocks as an sc-operator -/

section SubOp

/-- **The identity between the sc-structures of two equal sc-subspaces.** -/
def t4zSubOp (B : ScBanach) {S S' : Submodule ℝ (B 0)} (hS : S = S') (h : B.IsScSubspace S)
    (h' : B.IsScSubspace S') : ScOperator (B.ofSubspace h) (B.ofSubspace h') where
  lvl m := ((B.levelSub S m).subtypeL).codRestrict (B.levelSub S' m) fun x => hS ▸ x.2
  incl_comm _ _ := rfl

end SubOp

/-! ## 4. A section along a constant map is determined by its blocks -/

section Uniq

variable {m : ℕ} {X : NodalSurface m} {c : E} {A : SectionAtlas (E := E) X (fun _ => c)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {v : (blocks A δ h0 hmono) 0}

/-- **Two continuous sections along a constant map with the same blocks are equal**: on the
discs by the disc blocks, at the nodal points by the constants, and on the necks by the neck
blocks and the periodicity in `t` (the argument of `gwIsoU_eq_of_isRep`). -/
theorem t4z_eq_of_isRep {η η' : Section E X} (hcη : Continuous η) (hcη' : Continuous η')
    (h : IsRep η v) (h' : IsRep η' v) : η = η' := by
  have hc : IsContSection (fun _ : X.S => c) η := (nodeQ_isContSection_const c η).2 hcη
  have hc' : IsContSection (fun _ : X.S => c) η' := (nodeQ_isContSection_const c η').2 hcη'
  funext y
  refine (Module.finBasis ℝ E).ext_elem fun k => ?_
  change crd k (η y) = crd k (η' y)
  rcases A.cover y with ⟨i, p₀, hp₀, rfl⟩ | ⟨j, rfl | ⟨p₀, hp₀, rfl⟩⟩
  · have hp₀D : p₀ ∈ discD := mem_discD_of_core hp₀
    have hp2 : 1 / 4 ≤ p₀.2 ∧ p₀.2 ≤ 3 / 4 := by
      constructor <;> nlinarith [sq_nonneg p₀.1, sq_nonneg (p₀.2 - 1 / 4),
        sq_nonneg (p₀.2 - 3 / 4)]
    have hca := ((continuousOn_discRep A continuous_const hc i k).continuousAt
      (isOpen_discD.mem_nhds hp₀D)).sub ((continuousOn_discRep A continuous_const hc' i k
        ).continuousAt (isOpen_discD.mem_nhds hp₀D))
    have hae : (fun p => discRep A i k η p - discRep A i k η' p) =ᵐ[cyl] 0 := by
      filter_upwards [h.1 i k, h'.1 i k] with p h1 h2
      rw [← h1, ← h2, sub_self]; rfl
    have := eq_zero_of_ae_of_continuousAt (by linarith) (by linarith) hca hae
    rw [Pi.sub_apply, discRep_const (fun _ => rfl), discRep_const (fun _ => rfl),
      discCut_eq_one hp₀, one_mul, one_mul, sub_eq_zero] at this
    exact this
  · exact (h.2 j k).1.symm.trans (h'.2 j k).1
  · have hcst : crd k (η (A.node j)) = crd k (η' (A.node j)) :=
      (h.2 j k).1.symm.trans (h'.2 j k).1
    set s := p₀.1
    have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
    have key : ∀ t ∈ Ioo (0 : ℝ) 1, crd k (η (X.polar (A.hol j) (s, t))) -
        crd k (η' (X.polar (A.hol j) (s, t))) = 0 := by
      intro t ht
      have hq0 : ((s - A.s0 j, t) : ℝ × ℝ) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
        ⟨show (0 : ℝ) < s - A.s0 j by linarith, trivial⟩
      have hca := ((continuousOn_neckRep A continuous_const hc j k).continuousAt
        (hO.mem_nhds hq0)).sub ((continuousOn_neckRep A continuous_const hc' j k).continuousAt
          (hO.mem_nhds hq0))
      have hae : (fun p => neckRep A j k η p - neckRep A j k η' p) =ᵐ[cyl] 0 := by
        filter_upwards [(h.2 j k).2, (h'.2 j k).2] with p h1 h2
        rw [← h1, ← h2, sub_self]; rfl
      have := eq_zero_of_ae_of_continuousAt ht.1 ht.2 hca hae
      simp only [Pi.sub_apply, neckRep_const, vPolar] at this
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, one_mul, sub_add_cancel,
        hcst] at this
      linarith
    have hpc : Continuous fun t : ℝ => X.polar (A.hol j) (s, t) :=
      (A.continuousOn_polar j).comp_continuous (continuous_const.prodMk continuous_id)
        fun t => (show A.s0 j ≤ s by linarith)
    have hF : Continuous fun t : ℝ => crd k (η (X.polar (A.hol j) (s, t))) -
        crd k (η' (X.polar (A.hol j) (s, t))) :=
      ((crd k).continuous_of_finiteDimensional.comp (hcη.comp hpc)).sub
        ((crd k).continuous_of_finiteDimensional.comp (hcη'.comp hpc))
    have hcl := closure_minimal (fun t ht => key t ht) (isClosed_eq hF continuous_const)
    rw [closure_Ioo zero_ne_one] at hcl
    have hfr := hcl ⟨Int.fract_nonneg p₀.2, (Int.fract_lt_one p₀.2).le⟩
    have hp : X.polar (A.hol j) (s, Int.fract p₀.2) = X.polar (A.hol j) p₀ := by
      rw [← polar_add_int (A.hol j) s (Int.fract p₀.2) ⌊p₀.2⌋, Int.fract_add_floor]
    rw [← hp]
    exact sub_eq_zero.1 hfr

end Uniq

/-! ## 5. The constant sections are smooth points -/

section Cst

variable {c : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => c)}
  (J : AlmostComplexStructure E E) (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi)
  (hδ0 : 0 < δ 0) (hG : GlueCharts A)

/-- **The constant sections are smooth points of `H^{3,δ₀}_c`.** -/
theorem t4z_cstScN_smooth (e : E) :
    cstScN J hsm G δ h0 hmono hA hδ hδ0 hG e ∈ (secScN J hsm G δ h0 hmono hA hδ hδ0 hG).smooth := by
  refine (secScN J hsm G δ h0 hmono hA hδ hδ0 hG).mem_smooth_iff.2 fun m => ?_
  refine ⟨(cstLvN δ h0 hmono hA hδ m e : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) m), ?_⟩
  apply Subtype.ext
  exact ((blocks A δ h0 hmono).ofSubspaceScale_coe_toBase _ m _).trans
    (toBase_cstLvN δ h0 hmono hA hδ m e)

end Cst

/-! ## 6. Maps into the torus differing by a lattice vector -/

section Lattice

variable (L : TorusLattice E)

/-- Two differences of points of two balls of radius `1/4` differ by less than `1`. -/
lemma t4z_close {c₁ c₂ l₁ l₂ f f' g g' : E} (hf : dist (c₁ + f) l₁ < 1 / 4)
    (hf' : dist (c₁ + f') l₁ < 1 / 4) (hg : dist (c₂ + g) l₂ < 1 / 4)
    (hg' : dist (c₂ + g') l₂ < 1 / 4) : ‖(g - f) - (g' - f')‖ < 1 := by
  rw [dist_eq_norm] at hf hf' hg hg'
  have e : (g - f) - (g' - f') = ((c₂ + g - l₂) - (c₂ + g' - l₂)) -
      ((c₁ + f - l₁) - (c₁ + f' - l₁)) := by abel
  rw [e]
  calc ‖((c₂ + g - l₂) - (c₂ + g' - l₂)) - ((c₁ + f - l₁) - (c₁ + f' - l₁))‖
      ≤ ‖(c₂ + g - l₂) - (c₂ + g' - l₂)‖ + ‖(c₁ + f - l₁) - (c₁ + f' - l₁)‖ := norm_sub_le _ _
    _ ≤ (‖c₂ + g - l₂‖ + ‖c₂ + g' - l₂‖) + (‖c₁ + f - l₁‖ + ‖c₁ + f' - l₁‖) :=
        add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ < 1 := by linarith

/-- **Two maps into `T^{2n}` lifting to balls of radius `1/4` agree only up to a constant**: if
`π(c₂ + g) = π(c₁ + f)` with `c₁ + f`, `c₂ + g` in balls of radius `1/4`, then `g = f + e` with
`π(c₂ + e) = π(c₁)`. -/
theorem t4z_lattice {S : Type*} (z₀ : S) {f g : S → E} {c₁ c₂ l₁ l₂ : E}
    (hf : ∀ z, dist (c₁ + f z) l₁ < 1 / 4) (hg : ∀ z, dist (c₂ + g z) l₂ < 1 / 4)
    (h : ∀ z, torusPi L (c₂ + g z) = torusPi L (c₁ + f z)) :
    ∃ e : E, torusPi L (c₂ + e) = torusPi L c₁ ∧ ∀ z, g z = f z + e := by
  refine ⟨g z₀ - f z₀, ?_, fun z => ?_⟩
  · have e1 : c₂ + (g z₀ - f z₀) = (c₂ + g z₀) - (c₁ + f z₀) + c₁ := by abel
    rw [e1, map_add, map_sub, h z₀, sub_self, zero_add]
  · have hz := torus_eq_of_close L (v := (c₂ + g z) - (c₂ + g z₀))
      (w := (c₁ + f z) - (c₁ + f z₀)) (by rw [map_sub, map_sub, h z, h z₀]) (by
        have := t4z_close (hf z) (hf z₀) (hg z) (hg z₀)
        have e2 : (c₂ + g z - (c₂ + g z₀)) - (c₁ + f z - (c₁ + f z₀)) =
            (g z - f z) - (g z₀ - f z₀) := by abel
        rwa [e2])
    have e3 : g z = (c₂ + g z - (c₂ + g z₀)) + g z₀ := by abel
    rw [e3, hz]
    abel

end Lattice

end GWMemoir
