import Curvature.Restart.Completed.Spaces.Realizations
import Curvature.Strategy.CapSpaces.Coordinates
import Curvature.Strategy.CapSpaces.Tests

/-!
# The complex cap spaces and the completed wave spaces

Part 7, for `st:fd039-1:cap-spaces` and `st:fd039-1:closed-graph`. For complex values the spaces
agree, as sets of pairs of a.e. classes, with the spaces of `st:restart:completed-wave:spaces`, for
every leaf metric which is bounded above and below and has its first derivatives in `L³(dx)`. The
sizes agree as well. Completeness and the density of compact smooth pairs follow from there.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Strategy.CapSpaces

open Chart (christoffel)
open Sobolev (Domain axis Gradient HasWeakDeriv)
open Sobolev.Homogeneous
open Restart.Completed

local notation "X" => Domain 3

variable {G : LeafMetric} {Λ L : ℝ} {η : Ioc (0:ℝ) 1}

section Classes

theorem value_differential (V : HomOne) :
    HasDifferential (V.value : X → ℂ) (Restart.Completed.differential V) := fun i => by
  simp only [Restart.Completed.differential,cov_axis]
  exact V.weak.2 i

theorem position_hessian (u : Graph η) : HasHessian G
    (Restart.Completed.differential (Graph.position u)) (leafHessian G.form u) := fun i j => by
  refine weak_congr ((localH1_entries.mp (graph_localH1 u) j).weak i) .rfl (.of_forall fun x => ?_)
  exact (sub_add_cancel (cov₂ (Graph.hessian u x) (axis i) (axis j))
    (Restart.Completed.differential (Graph.position u) x
      (christoffel G.form x (axis i) (axis j)))).symm

/-- The pair of classes of an element of `E₀`. -/
def energyPair : Energy →+ Pair ℂ :=
  AddMonoidHom.mk' (fun u => ((valueL u.fst).1,u.snd.1)) fun u w =>
    Prod.ext (congrArg Subtype.val (map_add valueL u.fst w.fst)) rfl

/-- The pair of classes of an element of `E_*`. -/
def graphPair : Graph η →+ Pair ℂ :=
  AddMonoidHom.mk' (fun u => ((valueL (Graph.position u)).1,(valueL (Graph.velocity u)).1))
    fun u w => Prod.ext
      (congrArg Subtype.val ((congrArg valueL (map_add Graph.position u w)).trans (map_add _ _ _)))
      (congrArg Subtype.val ((congrArg valueL (map_add Graph.velocity u w)).trans (map_add _ _ _)))

variable (hG : SliceMetric G.form Λ L)
include hG

theorem value_first (V : HomOne) : IsFirst G (V.value : X → ℂ) ∧
    size₁ G (differential (V.value : X → ℂ)) = sizeZ G.form V := by
  have he : size₁ G (differential (V.value : X → ℂ)) = sizeZ G.form V :=
    size₁_congr (value_differential V).eq
  refine ⟨⟨(memLp_leaf hG.elliptic (by norm_num)).mpr (Lp.memLp _),⟨_,value_differential V⟩,?_⟩,he⟩
  rw [he]
  exact (size_differential hG V).1.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

theorem position_second (u : Graph η) : IsSecond G ((Graph.position u).value : X → ℂ) ∧
    size₂ G (hessian G ((Graph.position u).value : X → ℂ)) =
      eLpNorm (fun x => length₂ (G.form x) (leafHessian G.form u x)) 2 (leafVolume G.form) := by
  have h := (position_hessian (G := G) u).eq (value_differential _)
  have he : size₂ G (hessian G ((Graph.position u).value : X → ℂ)) =
      eLpNorm (fun x => length₂ (G.form x) (leafHessian G.form u x)) 2 (leafVolume G.form) :=
    size₂_congr h.2
  refine ⟨⟨⟨_,h.1⟩,?_⟩,he⟩
  rw [he]
  exact (size_hessian hG u).1.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Every element of `E₀` lies in the first space of the leaf, with the size `D₁`. -/
theorem energyPair_mem (u : Energy) : energyPair u ∈ firstSpace ℂ G ∧
    firstSize G (energyPair u) = sizeOne G.form u := by
  obtain ⟨h₁,h₂⟩ := value_first hG u.fst
  have hv : ((energyPair u).1 : X → ℂ) = u.fst.value := by
    change ((valueL u.fst : L6 ℂ) : X → ℂ) = _
    rw [valueL_apply]
  refine ⟨⟨hv ▸ h₁,(memLp_leaf hG.elliptic (by norm_num)).mpr (Lp.memLp u.snd)⟩,?_⟩
  rw [firstSize,hv,h₂]
  rfl

/-- Every element of `E_*` lies in the graph space of the leaf, with the size `D₂ + ηZ₀`. -/
theorem graphPair_mem (u : Graph η) : graphPair u ∈ graphSpace ℂ G ∧
    graphSize η G (graphPair u) =
      sizeTwo G.form u + ENNReal.ofReal η * sizeZ G.form (Graph.position u) := by
  obtain ⟨h₁,h₂⟩ := value_first hG (Graph.position u)
  obtain ⟨k₁,k₂⟩ := value_first hG (Graph.velocity u)
  obtain ⟨l₁,l₂⟩ := position_second hG u
  have hv : ((graphPair u).1 : X → ℂ) = (Graph.position u).value := by
    change ((valueL (Graph.position u) : L6 ℂ) : X → ℂ) = _
    rw [valueL_apply]
  have hw : ((graphPair u).2 : X → ℂ) = (Graph.velocity u).value := by
    change ((valueL (Graph.velocity u) : L6 ℂ) : X → ℂ) = _
    rw [valueL_apply]
  refine ⟨⟨hv ▸ h₁,hw ▸ k₁,hv ▸ l₁⟩,?_⟩
  rw [graphSize,hv,hw,h₂,k₂,l₂,sizeTwo]

omit hG in
theorem IsFirst.square_differential {v : X → ℂ} (hv : IsFirst G v) :
    SquareDifferential G.form v (differential v) :=
  ⟨differential_spec hv.weak,hv.square⟩

theorem IsSecond.square_hessian {v : X → ℂ} (h : IsSecond G v) (hv : IsFirst G v) :
    SquareHessian G.form (differential v) (hessian G v) := by
  obtain ⟨hp,-⟩ := hv.square_differential.exists_class hG hv.six
  refine ⟨hessian_measurable hv h,fun i j φ => ?_,h.square⟩
  have hl := localSquare_locallyIntegrable (localSquare_of_memLp (memLp_of_arr hp))
  have := Background.weakHessian_eq hG.positive.toIsMetricOn hl
    (P := fun x => hessian G v x + conn G.form (differential v) x) (hessian_spec h.weak i j) φ
  simp only [covariant_conn,add_sub_cancel_right] at this
  exact this

/-- The first space of the leaf is `E₀` as a set of pairs of classes. -/
theorem mem_first_iff {z : Pair ℂ} : z ∈ firstSpace ℂ G ↔ ∃ u : Energy, energyPair u = z := by
  constructor
  · intro h
    obtain ⟨-,V,hV,-⟩ := h.1.square_differential.exists_class hG h.1.six
    have hw : MemLp z.2 2 volume := (memLp_leaf hG.elliptic (by norm_num)).mp h.2
    refine ⟨WithLp.toLp 1 (V,hw.toLp _),Prod.ext (AEEqFun.ext ?_) (AEEqFun.ext hw.coeFn_toLp)⟩
    change ((valueL V : L6 ℂ) : X → ℂ) =ᵐ[volume] _
    rw [valueL_apply]
    exact hV
  · rintro ⟨u,rfl⟩
    exact (energyPair_mem hG u).1

/-- The graph space of the leaf is `E_*` as a set of pairs of classes. -/
theorem mem_graph_iff (η : Ioc (0:ℝ) 1) {z : Pair ℂ} :
    z ∈ graphSpace ℂ G ↔ ∃ u : Graph η, graphPair u = z := by
  constructor
  · intro h
    obtain ⟨u,h₁,h₂⟩ := (graph_iff_geometric hG η z.1 z.2).mpr ⟨h.1.six,h.2.1.six,
      ⟨_,h.1.square_differential,_,h.2.2.square_hessian hG h.1⟩,_,h.2.1.square_differential⟩
    refine ⟨u,Prod.ext (AEEqFun.ext ?_) (AEEqFun.ext ?_)⟩
    · change ((valueL (Graph.position u) : L6 ℂ) : X → ℂ) =ᵐ[volume] _
      rw [valueL_apply]
      exact h₁
    · change ((valueL (Graph.velocity u) : L6 ℂ) : X → ℂ) =ᵐ[volume] _
      rw [valueL_apply]
      exact h₂
  · rintro ⟨u,rfl⟩
    exact (graphPair_mem hG u).1

end Classes

section Realization

variable (hG : SliceMetric G.form Λ L)

/-- `E₀` with the seminorm of the leaf. -/
def ofEnergy : Energy →+ CapFirst ℂ G :=
  AddMonoidHom.mk' (fun u => ⟨energyPair u,(energyPair_mem hG u).1⟩) fun _ _ =>
    Subtype.ext (map_add energyPair _ _)

/-- `E_*` with the seminorm of the leaf. -/
def ofGraph : Graph η →+ CapGraph ℂ η G :=
  AddMonoidHom.mk' (fun u => ⟨graphPair u,(graphPair_mem hG u).1⟩) fun _ _ =>
    Subtype.ext (map_add graphPair _ _)

theorem ofEnergy_norm (u : Energy) : ENNReal.ofReal ‖ofEnergy hG u‖ = sizeOne G.form u :=
  (CapFirst.norm_eq _).trans (energyPair_mem hG u).2

theorem ofGraph_norm (u : Graph η) : ENNReal.ofReal ‖ofGraph hG u‖ =
    sizeTwo G.form u + ENNReal.ofReal η * sizeZ G.form (Graph.position u) :=
  (CapGraph.norm_eq _).trans (graphPair_mem hG u).2

theorem ofEnergy_surjective : Function.Surjective (ofEnergy hG) := fun z => by
  obtain ⟨u,hu⟩ := (mem_first_iff hG).mp z.2
  exact ⟨u,Subtype.ext hu⟩

theorem ofGraph_surjective : Function.Surjective (ofGraph (η := η) hG) := fun z => by
  obtain ⟨u,hu⟩ := (mem_graph_iff hG η).mp z.2
  exact ⟨u,Subtype.ext hu⟩

/-- Two sided bounds make an additive map a uniform embedding. -/
theorem bilipschitz_uniform {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (f : E →+ F) {K : ℝ} (h₁ : ∀ u, ‖f u‖ ≤ K * ‖u‖) (h₂ : ∀ u, ‖u‖ ≤ K * ‖f u‖) :
    IsUniformInducing f := by
  refine (AddMonoidHomClass.antilipschitz_of_bound f (K := K.toNNReal)
    fun u => ?_).isUniformInducing (AddMonoidHomClass.uniformContinuous_of_bound f K h₁)
  exact (h₂ u).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (norm_nonneg _))

theorem real_bound {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ENNReal.ofReal a ≤ ENNReal.ofReal c * ENNReal.ofReal b) : a ≤ c * b := by
  rw [← ENNReal.ofReal_mul hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hb)).mp h

theorem ofEnergy_bounds (u : Energy) : ‖ofEnergy hG u‖ ≤ Λ ^ (5/4:ℝ) * ‖u‖ ∧
    ‖u‖ ≤ Λ ^ (5/4:ℝ) * ‖ofEnergy hG u‖ := by
  have h := energy_equivalence hG u
  rw [← ofEnergy_norm hG] at h
  have hΛ := Real.rpow_nonneg hG.pos.le (5/4)
  exact ⟨real_bound (norm_nonneg _) hΛ h.1,real_bound (norm_nonneg _) hΛ h.2⟩

include hG in
theorem graphConstant_nonneg : 0 ≤ graphConstant Λ * (1 + L) :=
  mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hG.pos.le 4)) (by linarith [hG.nonneg])

theorem ofGraph_bounds (u : Graph η) : ‖ofGraph hG u‖ ≤ graphConstant Λ * (1 + L) * ‖u‖ ∧
    ‖u‖ ≤ graphConstant Λ * (1 + L) * ‖ofGraph hG u‖ := by
  have h := graph_equivalence hG u
  rw [← ofGraph_norm hG] at h
  have hc := graphConstant_nonneg hG
  exact ⟨real_bound (norm_nonneg _) hc h.1,real_bound (norm_nonneg _) hc h.2⟩

include hG

/-- The complex spaces of a bounded leaf are complete. -/
theorem complex_complete (η : Ioc (0:ℝ) 1) :
    CompleteSpace (CapFirst ℂ G) ∧ CompleteSpace (CapGraph ℂ η G) :=
  ⟨((bilipschitz_uniform (ofEnergy hG) (fun u => (ofEnergy_bounds hG u).1)
      fun u => (ofEnergy_bounds hG u).2).completeSpace_congr (ofEnergy_surjective hG)).mp
        inferInstance,
    ((bilipschitz_uniform (ofGraph hG) (fun u => (ofGraph_bounds hG u).1)
      fun u => (ofGraph_bounds hG u).2).completeSpace_congr (ofGraph_surjective hG)).mp
        inferInstance⟩

omit hG in
theorem test_class (φ : Test ℂ) : (valueL (testClass φ)).1 =
    AEEqFun.mk φ φ.continuous.aestronglyMeasurable := by
  refine AEEqFun.ext ?_
  change ((valueL (testClass φ) : L6 ℂ) : X → ℂ) =ᵐ[volume] _
  rw [valueL_apply]
  exact (testClass_value φ).trans (AEEqFun.coeFn_mk _ _).symm

/-- Compact smooth pairs are dense in the complex spaces of a bounded leaf. -/
theorem complex_dense (η : Ioc (0:ℝ) 1) :
    DenseRange (testFirst (𝕜 := ℂ) G) ∧ DenseRange (testGraph (𝕜 := ℂ) η G) := by
  constructor
  · have h := (ofEnergy_surjective hG).denseRange.comp energy_dense
      (bilipschitz_uniform (ofEnergy hG) (fun u => (ofEnergy_bounds hG u).1)
        fun u => (ofEnergy_bounds hG u).2).uniformContinuous.continuous
    have he : ofEnergy hG ∘ energyTest = testFirst G := funext fun z =>
      Subtype.ext (Prod.ext (test_class z.1) (AEEqFun.ext ((test_square z.2).coeFn_toLp.trans
        (AEEqFun.coeFn_mk _ _).symm)))
    rwa [he] at h
  · have h := (ofGraph_surjective hG).denseRange.comp (graph_dense η)
      (bilipschitz_uniform (ofGraph hG) (fun u => (ofGraph_bounds hG u).1)
        fun u => (ofGraph_bounds hG u).2).uniformContinuous.continuous
    have he : ofGraph hG ∘ graphTest η = testGraph η G := funext fun z => by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · exact (congrArg (fun V => (valueL V).1) (Graph.position_mk _ _ _ _)).trans (test_class z.1)
      · exact (congrArg (fun V => (valueL V).1) (Graph.velocity_mk _ _ _ _)).trans (test_class z.2)
    rwa [he] at h

end Realization

end Curvature.Strategy.CapSpaces
