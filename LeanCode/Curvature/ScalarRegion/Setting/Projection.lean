import Curvature.ScalarRegion.Setting.Graph
import Curvature.Cartan.Represented.Coarea

/-!
# The projected derivative on a cut optical face

Definition 124.1 (`st:scalar-region:setting`), G3. Smooth full
phases use the same pointwise formula. For a time cut both derivatives
are zero outside its real interior.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Cartan
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {K : Type*}

def projection (n x : Fin 3 → ℝ) (i : Fin 3) := x i - n i * ∑ j, n j * x j

theorem projection_orthogonal (n x : Fin 3 → ℝ) (hn : ∑ i, n i ^ 2 = 1) :
    ∑ i, n i * projection n x i = 0 := by
  simp only [projection,mul_sub,← mul_assoc,← sq,Finset.sum_sub_distrib,
    ← Finset.sum_mul,hn,one_mul,sub_self]

def normalEntry (C : Setting I g t) (p : M) (L : TangentSpace I p) (i : Fin 3) :=
  g p (L - normal I g t p) (C.e i.succ p)

def fullDerivative (C : Setting I g t) (z : K → M → ℝ) (p : M) (L : TangentSpace I p)
    (k : K) :=
  (mvfderiv I (z k) p L,projection (normalEntry C p L) (C.d (z k) p))

theorem normalEntry_unit (C : Setting I g t) (p : M) (L : TangentSpace I p)
    (hn : g p L L = 0) (ht : g p L (normal I g t p) = -1) :
    ∑ i, normalEntry C p L i ^ 2 = 1 := by
  let N := L - normal I g t p
  have he : g p N (normal I g t p) = 0 := by
    rw [show N = _ from rfl,map_sub,sub_apply,ht,normal_unit (C.timelike p),sub_self]
  have hh : g p N N = 1 := by
    unfold N
    rw [map_sub (g p),sub_apply,map_sub,map_sub,ht,hn,C.metric.symm p (normal I g t p) L,ht,
      normal_unit (C.timelike p)]
    norm_num
  have hf := (C.orthonormal p).ortho.squared N
  rw [Observer.form_apply,C.first,Fin.sum_univ_succ] at hf
  simp only [ContinuousLinearMap.toBilinForm_apply,C.coord,C.e_zero,he,hh,
    Connection.sign_succ,one_mul,mul_zero,show (0:ℝ)^2 = 0 by norm_num,zero_add,add_zero] at hf
  exact hf.symm

def derivativeLength [Fintype K] (d : K → ℝ × (Fin 3 → ℝ)) :=
  Real.sqrt (∑ k, ((d k).1 ^ 2 + ∑ i, (d k).2 i ^ 2))

def partialLength [Fintype K] (C : Setting I g t) (z : K → M → ℝ) (p : M) :=
  derivativeLength (fun k => (C.T (z k) p,C.d (z k) p))

variable {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {h : ReferenceSlab C J a b Φ}
    {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M] {ν : Measure Γ} {C₀ : ℝ}
    (P : PhaseFamily h C₀ ν) (z : K → M → ℝ) (γ : Γ) (w : Angular.Sphere)

def cutDerivative (p : M) : K → ℝ × (Fin 3 → ℝ) :=
  (t ⁻¹' interior (P.cut γ)).indicator
    (fun q => fullDerivative C z q (P.L γ w q)) p

theorem cutDerivative_end (p : M) (hp : t p ∉ interior (P.cut γ)) :
    cutDerivative P z γ w p = 0 := by rw [cutDerivative,indicator_of_notMem (show p ∉ t ⁻¹' interior (P.cut γ) from hp)]

theorem cutDerivative_interior (p : M) (hp : t p ∈ interior (P.cut γ)) :
    cutDerivative P z γ w p = fullDerivative C z p (P.L γ w p) ∧
    ∀ k, ∑ i, normalEntry C p (P.L γ w p) i * (cutDerivative P z γ w p k).2 i = 0 := by
  have he : cutDerivative P z γ w p = fullDerivative C z p (P.L γ w p) :=
    by rw [cutDerivative,indicator_of_mem (show p ∈ t ⁻¹' interior (P.cut γ) from hp)]
  refine ⟨he,fun k => ?_⟩
  rw [he]
  exact projection_orthogonal _ _ (normalEntry_unit C p _ (P.null _ _ _ hp)
    (P.normalized _ _ _ hp))

end Curvature.ScalarRegion
