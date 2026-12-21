import Curvature.Introduction.Maximal
import Curvature.Weighted.Spaces
import Curvature.Harmonic.ChartInclusion

/-!
# Smooth end charts and their Cartesian arrays

Definition 1.6 (`def:af-data`). The open domain is the whole complement
of the compact core. Its chart image is the full exterior of the closed
unit ball, including every point arbitrarily close to the finite end.
-/

open Filter MeasureTheory Module Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X)
open Weighted (exterior)

local notation "I" => 𝓘(ℝ, X)

structure EndChart (M : Type*) [TopologicalSpace M] [ChartedSpace X M] where
  core : Set M
  compact : IsCompact core
  chart : OpenPartialHomeomorph M X
  source : chart.source = coreᶜ
  target : chart.target = (exterior 1 : Set X)
  atlas : chart ∈ maximalAtlas I ∞ M

namespace EndChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] (c : EndChart M)

def domain : Opens M := ⟨c.coreᶜ, c.compact.isClosed.isOpen_compl⟩

omit [IsManifold I ∞ M] in
theorem mem_source (p : c.domain) : p.val ∈ c.chart.source := by rw [c.source]; exact p.property

omit [IsManifold I ∞ M] [T2Space M] in
theorem mem_target (x : exterior 1) : x.val ∈ c.chart.target := by rw [c.target]; exact x.property

def diffeo : c.domain ≃ₘ^∞⟮I, I⟯ (exterior 1) where
  toEquiv := {
    toFun p := ⟨c.chart p.val, by
      change _ ∈ (exterior 1 : Set X)
      rw [← c.target]
      exact c.chart.map_source (c.mem_source p)⟩
    invFun x := ⟨c.chart.symm x.val, by
      change _ ∈ c.coreᶜ
      rw [← c.source]
      exact c.chart.map_target (c.mem_target x)⟩
    left_inv p := Subtype.ext (c.chart.left_inv (c.mem_source p))
    right_inv x := Subtype.ext (c.chart.right_inv (c.mem_target x)) }
  contMDiff_toFun := by
    refine (ContMDiff.subtypeVal_comp_iff (exterior 1) _).mp ?_
    exact (contMDiffOn_of_mem_maximalAtlas c.atlas).comp_contMDiff contMDiff_subtype_val c.mem_source
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff c.domain _).mp ?_
    exact (contMDiffOn_symm_of_mem_maximalAtlas c.atlas).comp_contMDiff
      contMDiff_subtype_val c.mem_target

theorem of_diffeo {K : Set M} (hK : IsCompact K)
    (e : (⟨Kᶜ,hK.isClosed.isOpen_compl⟩ : Opens M) ≃ₘ^∞⟮I, I⟯ (exterior 1)) :
    ∃ c : EndChart M, c.core = K ∧ (∀ p, c.chart p.val = (e p).val) ∧
      ∀ x, c.chart.symm x.val = (e.symm x).val := by
  let U : Opens M := ⟨Kᶜ,hK.isClosed.isOpen_compl⟩
  let V := exterior 1
  have hn : Nonempty V := by
    refine ⟨⟨EuclideanSpace.single (0 : Fin 3) (2:ℝ), ?_⟩⟩
    change 1 < ‖EuclideanSpace.single (0 : Fin 3) (2:ℝ)‖
    norm_num
  have hu : Nonempty U := hn.map e.symm
  let a := U.openPartialHomeomorphSubtypeCoe hu
  let b := V.openPartialHomeomorphSubtypeCoe hn
  let f := e.toHomeomorph.toOpenPartialHomeomorph
  let χ := (a.symm.trans f).trans b
  have ha : a.target = U := U.openPartialHomeomorphSubtypeCoe_target hu
  have hb : b.target = V := V.openPartialHomeomorphSubtypeCoe_target hn
  have hs : χ.source = (U : Set M) := by
    ext x
    change (x ∈ a.target ∧ a.symm x ∈ f.source) ∧ _ ↔ _
    exact ⟨fun h => ha ▸ h.1.1,fun h => ⟨⟨ha.symm ▸ h,trivial⟩,trivial⟩⟩
  have ht : χ.target = (V : Set X) := by
    ext x
    change x ∈ b.target ∧ _ ↔ _
    exact ⟨fun h => hb ▸ h.1,fun h => ⟨hb.symm ▸ h, trivial, trivial⟩⟩
  have hc : χ ∈ maximalAtlas I ∞ M := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    rw [hs,ht]
    exact ⟨contMDiff_subtype_val.comp_contMDiffOn
      (e.contMDiff.comp_contMDiffOn (Harmonic.inverse_smooth U hu)),
      contMDiff_subtype_val.comp_contMDiffOn
      (e.symm.contMDiff.comp_contMDiffOn (Harmonic.inverse_smooth V hn))⟩
  refine ⟨⟨K,hK,χ,hs,ht,hc⟩,rfl,fun p => ?_,fun x => ?_⟩
  · exact congrArg (fun z => (e z).val) (a.left_inv (show p ∈ a.source from trivial))
  · exact congrArg (fun z => (e.symm z).val) (b.left_inv (show x ∈ b.source from trivial))

abbrev Array := EuclideanSpace ℝ (Fin 3 × Fin 3)

def array (k : BilinearField I M) (x : X) : Array :=
  WithLp.toLp 2 fun ij => Atlas.coefficients c.chart k x (Initial.basis ij.1) (Initial.basis ij.2)

def metricArray (g : BilinearField I M) (x : X) : Array :=
  WithLp.toLp 2 fun ij => c.array g x ij - if ij.1 = ij.2 then 1 else 0

def vector (x : X) (i : Fin 3) : TangentSpace I (c.chart.symm x) :=
  mfderiv I I c.chart.symm x (Sobolev.axis i)

omit [IsManifold I ∞ M] [T2Space M] in
theorem array_apply (k : BilinearField I M) (x : X) (i j : Fin 3) :
    c.array k x (i,j) = k (c.chart.symm x) (c.vector x i) (c.vector x j) := by
  simp only [array, vector, WithLp.ofLp_toLp, Initial.basis, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  rfl

omit [IsManifold I ∞ M] [T2Space M] in
theorem metricArray_apply (g : BilinearField I M) (x : X) (i j : Fin 3) :
    c.metricArray g x (i,j) = g (c.chart.symm x) (c.vector x i) (c.vector x j) -
      if i = j then 1 else 0 := by
  simp only [metricArray,WithLp.ofLp_toLp,array_apply]

omit [IsManifold I ∞ M] [T2Space M] in
theorem array_smooth {k : BilinearField I M} (hk : Atlas.SmoothEntries Initial.basis k) :
    ContDiffOn ℝ ∞ (c.array k) (exterior 1) := by
  rw [← c.target]
  exact contDiffOn_euclidean.mpr fun ij => hk _ c.atlas ij.1 ij.2

omit [T2Space M] in
theorem metricArray_smooth {g : BilinearField I M} (hg : IsRiemannian I g) :
    ContDiffOn ℝ ∞ (c.metricArray g) (exterior 1) := by
  refine contDiffOn_euclidean.mpr fun ij => ?_
  have h := (Atlas.smooth_entries_iff Initial.basis).mpr (hg.chart_metric c.atlas).smooth
  rw [← c.target]
  exact (h ij.1 ij.2).sub contDiffOn_const

end EndChart
end Curvature
