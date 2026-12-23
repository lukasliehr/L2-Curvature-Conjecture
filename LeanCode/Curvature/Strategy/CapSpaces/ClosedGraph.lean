import Curvature.Strategy.CapSpaces.Complex
import Curvature.Strategy.CapSpaces.RealPart

/-!
# Uniform realizations on a closed interval of leaves

Part 7, `st:fd039-1:closed-graph`. The metrics are jointly smooth on `[0,S] × ℝ³`, between `Q⁻¹I`
and `QI`, with `L = sup_t ‖D_xg(t)‖_{L³(dx)}` finite. For complex values all claims follow from the
completed wave spaces. The inclusion of the scalars into the complex numbers has a contractive left
inverse, which gives the same claims for real values. A path on a subinterval, possibly a single
time, is extended to `[0,S]` by its boundary values.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Strategy.CapSpaces

open Chart (Form christoffel)
open Sobolev (Domain axis Gradient HasWeakDeriv)
open Sobolev.Homogeneous
open Restart.Completed

local notation "X" => Domain 3

variable {𝕜 : Type*} [RCLike 𝕜] {η : Ioc (0:ℝ) 1}

section Euclid

theorem sizeZ_euclid (V : HomOne) :
    sizeZ LeafMetric.euclid.form V = ENNReal.ofReal ‖V.gradient‖ := by
  rw [norm_gradient_eq]
  exact euclid_size₁ _

/-- The coordinate norm of the first space is the norm of `E₀`. -/
theorem energyPair_euclid (u : Energy) :
    firstSize LeafMetric.euclid (energyPair u) = ENNReal.ofReal ‖u‖ := by
  rw [(energyPair_mem euclid_slice u).2,sizeOne,sizeZ_euclid,energy_norm,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),Lp.norm_def u.snd,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact congrArg (ENNReal.ofReal ‖u.fst.gradient‖ + eLpNorm u.snd 2 ·) euclid_measure

/-- The coordinate norm of the graph space is the norm of `E_*`. -/
theorem graphPair_euclid (u : Graph η) :
    graphSize η LeafMetric.euclid (graphPair u) = ENNReal.ofReal ‖u‖ := by
  have h : eLpNorm (fun x => length₂ (LeafMetric.euclid.form x)
      (leafHessian LeafMetric.euclid.form u x)) 2 (leafVolume LeafMetric.euclid.form) =
        ENNReal.ofReal ‖Graph.hessian u‖ := by
    rw [norm_hessian_eq]
    refine (euclid_size₂ _).trans ?_
    have he (x : X) : leafHessian LeafMetric.euclid.form u x = cov₂ (Graph.hessian u x) := by
      ext a b
      change cov₂ (Graph.hessian u x) a b - Restart.Completed.differential (Graph.position u) x
        (christoffel LeafMetric.euclid.form x a b) = _
      rw [euclid_christoffel]
      simp
    simp only [he]
  rw [(graphPair_mem euclid_slice u).2,sizeTwo,h,sizeZ_euclid,sizeZ_euclid,graph_enorm]

theorem ofGraph_isometry : Isometry (ofGraph (η := η) euclid_slice) :=
  AddMonoidHomClass.isometry_of_norm _ fun u => by
    have h := (CapGraph.norm_eq (ofGraph euclid_slice u)).trans (graphPair_euclid u)
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).mp h

end Euclid

section Field

variable {G : LeafMetric} {u : Pair 𝕜}

theorem mem_first_complex :
    u ∈ firstSpace 𝕜 G ↔ Pair.map (toComplex 𝕜) u ∈ firstSpace ℂ G := by
  refine ⟨fun h => (IsFirstPair.map h (norm_nonneg _) (toComplex 𝕜).le_opNorm).1,fun h => ?_⟩
  have := (IsFirstPair.map h (norm_nonneg _) (ofComplex 𝕜).le_opNorm).1
  rwa [Pair.map_retract ofComplex_toComplex] at this

theorem mem_graph_complex :
    u ∈ graphSpace 𝕜 G ↔ Pair.map (toComplex 𝕜) u ∈ graphSpace ℂ G := by
  refine ⟨fun h => (IsGraphPair.map (η := 0) h (norm_nonneg _) (toComplex 𝕜).le_opNorm).1,
    fun h => ?_⟩
  have := (IsGraphPair.map (η := 0) h (norm_nonneg _) (ofComplex 𝕜).le_opNorm).1
  rwa [Pair.map_retract ofComplex_toComplex] at this

theorem firstSize_complex (h : u ∈ firstSpace 𝕜 G) :
    firstSize G (Pair.map (toComplex 𝕜) u) = firstSize G u := by
  have h₁ := (CapFirst.norm_eq (CapFirst.map (toComplex 𝕜) ⟨u,h⟩)).symm
  rw [(CapFirst.retract toComplex_norm ofComplex_norm ofComplex_toComplex ⟨u,h⟩).2,
    CapFirst.norm_eq] at h₁
  exact h₁

theorem graphSize_complex (h : u ∈ graphSpace 𝕜 G) :
    graphSize η G (Pair.map (toComplex 𝕜) u) = graphSize η G u := by
  have h₁ := (CapGraph.norm_eq (η := η) (CapGraph.map (toComplex 𝕜) ⟨u,h⟩)).symm
  rw [(CapGraph.retract toComplex_norm ofComplex_norm ofComplex_toComplex ⟨u,h⟩).2,
    CapGraph.norm_eq] at h₁
  exact h₁

end Field

section Leaf

variable {G : LeafMetric} {Λ L : ℝ} (hG : SliceMetric G.form Λ L)
include hG

/-- The first space of a bounded leaf is the coordinate space, with equivalent norms. -/
theorem first_realization (𝕜 : Type*) [RCLike 𝕜] :
    firstSpace 𝕜 G = firstSpace 𝕜 LeafMetric.euclid ∧ ∀ u ∈ firstSpace 𝕜 LeafMetric.euclid,
      firstSize G u ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * firstSize LeafMetric.euclid u ∧
        firstSize LeafMetric.euclid u ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * firstSize G u := by
  have he : firstSpace 𝕜 G = firstSpace 𝕜 LeafMetric.euclid := by
    ext u
    rw [mem_first_complex,mem_first_iff hG,mem_first_complex (G := LeafMetric.euclid),
      mem_first_iff euclid_slice]
  refine ⟨he,fun u hu => ?_⟩
  rw [← firstSize_complex hu,← firstSize_complex (he ▸ hu : u ∈ firstSpace 𝕜 G)]
  obtain ⟨z,hz⟩ := (mem_first_iff euclid_slice).mp (mem_first_complex.mp hu)
  rw [← hz,energyPair_euclid,(energyPair_mem hG z).2]
  exact energy_equivalence hG z

/-- The graph space of a bounded leaf is the coordinate space, with equivalent norms. -/
theorem graph_realization (𝕜 : Type*) [RCLike 𝕜] (η : Ioc (0:ℝ) 1) :
    graphSpace 𝕜 G = graphSpace 𝕜 LeafMetric.euclid ∧ ∀ u ∈ graphSpace 𝕜 LeafMetric.euclid,
      graphSize η G u ≤ ENNReal.ofReal (10 * (1 + 4 / √3) * Λ ^ 4 * (1 + L)) *
          graphSize η LeafMetric.euclid u ∧
        graphSize η LeafMetric.euclid u ≤
          ENNReal.ofReal (10 * (1 + 4 / √3) * Λ ^ 4 * (1 + L)) * graphSize η G u := by
  have he : graphSpace 𝕜 G = graphSpace 𝕜 LeafMetric.euclid := by
    ext u
    rw [mem_graph_complex,mem_graph_iff hG η,mem_graph_complex (G := LeafMetric.euclid),
      mem_graph_iff euclid_slice η]
  refine ⟨he,fun u hu => ?_⟩
  rw [← graphSize_complex hu,← graphSize_complex (he ▸ hu : u ∈ graphSpace 𝕜 G)]
  obtain ⟨z,hz⟩ := (mem_graph_iff euclid_slice η).mp (mem_graph_complex.mp hu)
  rw [← hz,graphPair_euclid,(graphPair_mem hG z).2]
  exact graph_equivalence hG z

/-- Both spaces of a bounded leaf are the completions of the compact smooth pairs. The seminorms are
norms, the spaces are complete, and the test pairs are dense. -/
theorem leaf_completion (𝕜 : Type*) [RCLike 𝕜] (η : Ioc (0:ℝ) 1) :
    ((∀ u : CapFirst 𝕜 G, ‖u‖ = 0 → u = 0) ∧ CompleteSpace (CapFirst 𝕜 G) ∧
      DenseRange (testFirst (𝕜 := 𝕜) G)) ∧
    (∀ u : CapGraph 𝕜 η G, ‖u‖ = 0 → u = 0) ∧ CompleteSpace (CapGraph 𝕜 η G) ∧
      DenseRange (testGraph (𝕜 := 𝕜) η G) := by
  obtain ⟨c₁,c₂⟩ := complex_complete hG η
  obtain ⟨d₁,d₂⟩ := complex_dense hG η
  refine ⟨⟨fun u hu => ?_,CapFirst.complete toComplex_norm ofComplex_norm ofComplex_toComplex,
    CapFirst.dense toComplex_norm ofComplex_norm ofComplex_toComplex d₁⟩,fun u hu => ?_,
    CapGraph.complete toComplex_norm ofComplex_norm ofComplex_toComplex,
    CapGraph.dense toComplex_norm ofComplex_norm ofComplex_toComplex d₂⟩
  · obtain ⟨h₁,h₂⟩ := CapFirst.retract toComplex_norm ofComplex_norm ofComplex_toComplex u
    obtain ⟨z,hz⟩ := ofEnergy_surjective hG (CapFirst.map (toComplex 𝕜) u)
    have h := (ofEnergy_bounds hG z).2
    rw [hz,h₂,hu,mul_zero] at h
    rw [← h₁,← hz,norm_eq_zero.mp (h.antisymm (norm_nonneg z)),map_zero,map_zero]
  · obtain ⟨h₁,h₂⟩ := CapGraph.retract toComplex_norm ofComplex_norm ofComplex_toComplex u
    obtain ⟨z,hz⟩ := ofGraph_surjective hG (CapGraph.map (toComplex 𝕜) u)
    have h := (ofGraph_bounds hG z).2
    rw [hz,h₂,hu,mul_zero] at h
    rw [← h₁,← hz,norm_eq_zero.mp (h.antisymm (norm_nonneg z)),map_zero,map_zero]

end Leaf

section Interval

variable {g : ℝ → X → Form X} {S Q : ℝ}

/-- The number `L = sup_{0 ≤ t ≤ S} ‖D_xg(t)‖_{L³(dx)}` with Euclidean array lengths. -/
def slopeSup (g : ℝ → X → Form X) (S : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Icc 0 S, eLpNorm (fun x => arr₃ (fderiv ℝ (g t) x)) 3 volume

variable (h : LeafMetrics g 0 S Q)

/-- The metric of one leaf. -/
def leafMetric (t : Icc 0 S) : LeafMetric where
  form := g t
  smooth := slice_smooth h.smooth t.2
  positive x := (h.elliptic t t.2 x).positive

include h in
/-- The supremum over all times is the essential supremum. -/
theorem slopeSup_eq : slopeSup g S = metricSlope g 0 S :=
  le_antisymm (iSup₂_le fun _ ht => h.slope_le ht) (essSup_le_of_ae_le _
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t ht =>
      le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
        eLpNorm (fun x => arr₃ (fderiv ℝ (g t) x)) 3 volume) t ht)))

/-- Lemma `st:fd039-1:closed-graph`, the spaces at every time of `[0,S]`. The coordinate and the
slice spaces consist of the same pairs of classes, the norms are equivalent in both directions with
factors `Q^{5/4}` and `10(1+4/√3)Q⁴(1+L)`, and all four spaces are the completions of the compact
smooth pairs. -/
theorem closed_graph_spaces (hL : slopeSup g S < ⊤) (𝕜 : Type*) [RCLike 𝕜] (η : Ioc (0:ℝ) 1)
    (t : Icc 0 S) :
    let G := leafMetric h t
    let E := LeafMetric.euclid
    (firstSpace 𝕜 G = firstSpace 𝕜 E ∧ ∀ u ∈ firstSpace 𝕜 E,
      firstSize G u ≤ ENNReal.ofReal (Q ^ (5/4:ℝ)) * firstSize E u ∧
        firstSize E u ≤ ENNReal.ofReal (Q ^ (5/4:ℝ)) * firstSize G u) ∧
    (graphSpace 𝕜 G = graphSpace 𝕜 E ∧ ∀ u ∈ graphSpace 𝕜 E,
      graphSize η G u ≤ ENNReal.ofReal (10 * (1 + 4 / √3) * Q ^ 4 * (1 + (slopeSup g S).toReal)) *
          graphSize η E u ∧
        graphSize η E u ≤ ENNReal.ofReal
          (10 * (1 + 4 / √3) * Q ^ 4 * (1 + (slopeSup g S).toReal)) * graphSize η G u) ∧
    ∀ G' ∈ ({E,G} : Set LeafMetric),
      ((∀ u : CapFirst 𝕜 G', ‖u‖ = 0 → u = 0) ∧ CompleteSpace (CapFirst 𝕜 G') ∧
        DenseRange (testFirst (𝕜 := 𝕜) G')) ∧
      (∀ u : CapGraph 𝕜 η G', ‖u‖ = 0 → u = 0) ∧ CompleteSpace (CapGraph 𝕜 η G') ∧
        DenseRange (testGraph (𝕜 := 𝕜) η G') := by
  rw [slopeSup_eq h] at hL ⊢
  have hG : SliceMetric (leafMetric h t).form Q (metricSlope g 0 S).toReal := h.slice hL t.2
  refine ⟨first_realization hG 𝕜,graph_realization hG 𝕜 η,?_⟩
  rintro G' (rfl|rfl)
  · exact leaf_completion euclid_slice 𝕜 η
  · exact leaf_completion hG 𝕜 η

/-- The complex path in the completed wave space with a given complexified path. -/
theorem complex_path {J : Type*} [TopologicalSpace J] (u : C(J,CapGraph 𝕜 η LeafMetric.euclid)) :
    ∃ U : C(J,Graph η), ∀ t, graphPair (U t) = Pair.map (toComplex 𝕜) (u t).1 := by
  let F := ofGraph (η := η) euclid_slice
  have hF : Isometry F := ofGraph_isometry
  have hs : Function.Surjective F := ofGraph_surjective euclid_slice
  have hr (z) : F (Function.surjInv hs z) = z := Function.surjInv_eq hs z
  have hi : Isometry (Function.surjInv hs) := fun a b => by
    rw [← hF.edist_eq,hr,hr]
  have hm : Continuous (CapGraph.map (η := η) (G := LeafMetric.euclid) (toComplex 𝕜)) :=
    (AddMonoidHomClass.uniformContinuous_of_bound _ 1 fun u =>
      (CapGraph.norm_map toComplex_norm u).trans_eq (one_mul _).symm).continuous
  refine ⟨⟨fun t => Function.surjInv hs (CapGraph.map (toComplex 𝕜) (u t)),
    hi.continuous.comp (hm.comp u.continuous)⟩,fun t => ?_⟩
  exact congrArg Subtype.val (hr (CapGraph.map (toComplex 𝕜) (u t)))

theorem path_hessian {G : LeafMetric} {U : Graph η} {u : CapGraph 𝕜 η LeafMetric.euclid}
    (hU : graphPair U = Pair.map (toComplex 𝕜) u.1) :
    leafHessian G.form U =ᵐ[volume] hessian G (toComplex 𝕜 ∘ u.1.1) := by
  have hv : ((Graph.position U).value : X → ℂ) =ᵐ[volume] toComplex 𝕜 ∘ u.1.1 := by
    refine .trans (.of_eq ?_) (Pair.map_fst (toComplex 𝕜) u.1)
    rw [← hU]
    change _ = ((valueL (Graph.position U) : L6 ℂ) : X → ℂ)
    rw [valueL_apply]
  rw [← hessian_congr hv]
  exact ((position_hessian U).eq (value_differential _)).2.symm

/-- Lemma `st:fd039-1:closed-graph`, the Hessian along a path. For `0 ≤ s ≤ b ≤ S` and a continuous
path of pairs in the coordinate norm, the Hessian on the leaves is strongly continuous in `L²(dx)`,
as an array in the Cartesian basis and in a jointly smooth orthonormal frame. -/
theorem closed_graph_path (hL : slopeSup g S < ⊤) {e : ℝ → X → Fin 3 → X} (he : LeafFrame g e 0 S)
    {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) (hb : b ≤ S)
    (u : C(Icc s b,CapGraph 𝕜 η LeafMetric.euclid)) :
    let G (t : Icc s b) := leafMetric h ⟨t,hs.trans t.2.1,t.2.2.trans hb⟩
    (∃ H : C(Icc s b,Square (Gradient 3 (Gradient 3 𝕜))), ∀ t,
      (H t : X → Gradient 3 (Gradient 3 𝕜)) =ᵐ[volume]
        fun x => arr₂ (hessian (G t) (u t).1.1 x)) ∧
    ∃ H : C(Icc s b,Square (Gradient 3 (Gradient 3 𝕜))), ∀ t,
      (H t : X → Gradient 3 (Gradient 3 𝕜)) =ᵐ[volume]
        fun x => frameArr (e t x) (hessian (G t) (u t).1.1 x) := by
  intro G
  rw [slopeSup_eq h] at hL
  let i : C(Icc s b,Icc 0 S) :=
    ⟨fun t => ⟨t,hs.trans t.2.1,t.2.2.trans hb⟩,by fun_prop⟩
  let r : C(Icc 0 S,Icc s b) := ⟨fun t => projIcc s b hsb t,by fun_prop⟩
  have hr (t : Icc s b) : r (i t) = t := projIcc_val hsb t
  obtain ⟨U,hU⟩ := complex_path (u.comp r)
  have hh (t : Icc s b) : leafHessian (g t) (U (i t)) =ᵐ[volume]
      hessian (G t) (toComplex 𝕜 ∘ (u t).1.1) :=
    path_hessian (G := G t) ((hU (i t)).trans (by rw [ContinuousMap.comp_apply,hr]))
  obtain ⟨H₁,h₁⟩ := h.hessian_continuous hL U
  obtain ⟨H₂,h₂⟩ := h.hessian_continuous_frame hL he U
  constructor
  · refine hessian_path (T := toComplex 𝕜) (R := ofComplex 𝕜) ofComplex_toComplex u G
      (fun _ _ => axis) (H₁.comp i) fun t => ?_
    filter_upwards [h₁ (i t),hh t] with x k₁ k₂
    rw [ContinuousMap.comp_apply,k₁,← k₂]
    rfl
  · refine hessian_path (T := toComplex 𝕜) (R := ofComplex 𝕜) ofComplex_toComplex u G
      (fun t => e t) (H₂.comp i) fun t => ?_
    filter_upwards [h₂ (i t),hh t] with x k₁ k₂
    rw [ContinuousMap.comp_apply,k₁,← k₂]
    rfl

end Interval

end Curvature.Strategy.CapSpaces
