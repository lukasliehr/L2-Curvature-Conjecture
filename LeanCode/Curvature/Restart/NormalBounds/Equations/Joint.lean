import Curvature.ClassicalLapse.NormalFields
import Curvature.ClassicalLapse.InitialCharts.Basic
import Curvature.Restart.WeightedExterior.Evolution

/-!
# Fixed end coordinates on the original normal product

For step 1 of `st:fd204-2:normal-bounds`, work directly with the
pulled-back fields of the given development. Every chart extension
of the smooth normal product gives a common local extension of all
three fields. In particular this retains the original labels and
open ambient germs at an included upper endpoint.
-/

open Set Filter IsManifold Manifold Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Development
open Harmonic (X metricMatrix)
open Temporal (Leaf)
open ClassicalLapse (EndData)
open Weighted (exterior)
open Restart.Exterior (Joint Evolution Terminal Slice kNormSq kSquare nHess)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "R₁" => 𝓘(ℝ,ℝ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u
variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (hd : d.Smooth) (H : EndData D)
    {b Λ A : ℝ}


def endG (r : ℝ) := metricMatrix H.Φ (d.product.metric r)
def endK (r : ℝ) := metricMatrix H.Φ (d.product.second d.space r)
def endN (r : ℝ) := d.labelLapse r ∘ H.Φ.symm

theorem end_initial :
    d.endG H 0 = metricMatrix H.Φ D.g ∧ d.endK H 0 = metricMatrix H.Φ D.k := by
  rw [endG,endK,d.initial_metric,d.initial_second]
  exact ⟨rfl,rfl⟩

namespace EndEquations

def entries : Chart.Form X →L[ℝ] RicciCoordinates.Mat 3 :=
  LinearMap.toContinuousLinearMap {
    toFun B := Matrix.of fun i j => B (axis i) (axis j)
    map_add' _ _ := by ext; rfl
    map_smul' _ _ := by ext; rfl }

theorem sub : (exterior (2*H.R) : Set X) ⊆ H.Φ.target := by
  rw [H.target]
  exact fun _ hx => lt_trans (by linarith [H.pos] : H.R < 2*H.R) hx

end EndEquations
open EndEquations (entries sub)

include hd in
theorem end_joint {U : Set ℝ} (hJ : U ⊆ J.carrier) :
    Joint U (2*H.R) (d.endG H) ∧ Joint U (2*H.R) (d.endK H) ∧
      Joint U (2*H.R) (d.endN H) := by
  let P := (d.smooth_product hd).2.1
  have he (r : ℝ) (hr : r ∈ U) (x : X) (hx : x ∈ exterior (2*H.R)) :
      ∃ (C : NormalLapse.Patch I g J.toDomain t F H.Φ), (r,x) ∈ C.W ∧
        ∀ z ∈ C.W ∩ (U ×ˢ (exterior (2*H.R) : Set X)),
          entries (C.h z) = d.endG H z.1 z.2 ∧
          entries (NormalFoliation.k C.n C.B z) = d.endK H z.1 z.2 ∧
          C.n z = d.endN H z.1 z.2 := by
    obtain ⟨p,hp,rfl⟩ := H.Φ.surjOn (sub H hx)
    obtain ⟨C,hC⟩ := P.patch H.atlas (hJ hr) hp
    refine ⟨C,hC,?_⟩
    rintro ⟨a,y⟩ ⟨hw,ha,hy⟩
    obtain ⟨q,hq,rfl⟩ := H.Φ.surjOn (sub H hy)
    dsimp only
    rw [C.spatial a (hJ ha) q hq hw,C.second P H.atlas (hJ ha) hq hw,
      C.lapse a (hJ ha) q hq hw,endN,Function.comp_apply,H.Φ.left_inv hq]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨?_,?_,?_⟩ <;> intro r hr x hx <;> obtain ⟨C,hC,h⟩ := he r hr x hx
  · exact ⟨_,_,C.block.isOpen,hC,entries.contDiff.comp_contDiffOn C.block.spatial,
      fun z hz => (h z hz).1⟩
  · exact ⟨_,_,C.block.isOpen,hC,entries.contDiff.comp_contDiffOn C.block.k_smooth,
      fun z hz => (h z hz).2.1⟩
  · exact ⟨_,_,C.block.isOpen,hC,C.block.lapse,fun z hz => (h z hz).2.2⟩

theorem end_positive {r : ℝ} (hr : r ∈ J.carrier) {x : X} (hx : x ∈ exterior (2*H.R)) :
    (d.endG H r x).PosDef :=
  (Harmonic.coordinate_metric (d.product.riemannian d.space ⟨r,hr⟩) H.atlas).pos _ (sub H hx)

include hd in
theorem end_terminal (hb : 0 < b) (hJ : Icc 0 b ⊆ J.carrier) :
    Terminal (2*H.R) b (d.endG H) (d.endK H) := by
  have h := d.end_joint hd H hJ
  exact ⟨h.1,h.2.1,fun _ hx => d.end_positive H (hJ (right_mem_Icc.mpr
    hb.le)) hx⟩

end Curvature.Development
