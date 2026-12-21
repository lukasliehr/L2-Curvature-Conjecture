import Curvature.Measure.Coarea.Transported.Basic

/-!
# The two transported spatial columns and the area density

In st:coarea:transported, the columns belong to the common kernel of
the labels. Together they parametrize the entire screen.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)

local notation "S" => 𝓘(ℝ,V)
variable [IsManifold I ∞ M]

local notation "R" => (𝓡∂ 3)
local notation "B" => 𝓘(ℝ,ℝ × Plane)
local notation "F" => 𝓘(ℝ,ℝ × (ℝ × Plane))

namespace TransportedChart
open Chart

variable {h} {s : ℝ} {J' : Set ℝ} {W : Set Plane} (X : TransportedChart h s J' W)
    {z : ℝ × Plane}

abbrev basis := EuclideanSpace.basisFun (Fin 2) ℝ

def free (z : ℝ × Plane) : Plane →L[ℝ] TangentSpace I (X.map z) :=
  (mfderiv B I X.map z).comp (ContinuousLinearMap.inr ℝ ℝ Plane)

def columns (z : ℝ × Plane) (i : Fin 2) : TangentSpace I (X.map z) := X.free z (basis i)

theorem free_screen (hz : z ∈ X.source) (v : Plane) :
    X.free z v ∈ (h.screen (X.map z)).plane :=
  (h.screen_iff _ _).mpr ⟨X.time_derivative hz (0,v), X.label_derivative hz _⟩

theorem free_injective (hz : z ∈ X.source) : Function.Injective (X.free z) :=
  fun _ _ he => congrArg Prod.snd (X.map_injective hz he)

theorem columns_independent (hz : z ∈ X.source) : LinearIndependent ℝ (X.columns z) :=
  basis.toBasis.linearIndependent.map' (X.free z).toLinearMap
    (LinearMap.ker_eq_bot.mpr (X.free_injective hz))

theorem columns_span (hz : z ∈ X.source) :
    Submodule.span ℝ (range (X.columns z)) = (h.screen (X.map z)).plane := by
  letI := tangent_finite I (X.map z)
  have he : X.columns z = (X.free z).toLinearMap ∘ basis.toBasis := rfl
  rw [he,Set.range_comp,← Submodule.map_span,basis.toBasis.span_eq,Submodule.map_top]
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    exact X.free_screen hz v
  · rw [LinearMap.finrank_range_of_inj (X.free_injective hz),
      (h.screen_valid _).finrank_plane, tangent_finrank, h.dimension]
    exact le_of_eq (finrank_euclideanSpace_fin.symm)

def form (z : ℝ × Plane) : Form Plane := pullForm (X.free z) (g (X.map z))

def gamma (z : ℝ × Plane) := gram (X.form z) basis.toBasis

def density (z : ℝ × Plane) := Real.sqrt (X.gamma z).det

def chi (z : ℝ × Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  letI := tangent_finite I (X.map z)
  Matrix.of fun i j => Curvature.Optical.bilinear (h.chi (X.map z)) (X.columns z i) (X.columns z j)

theorem gamma_apply (z : ℝ × Plane) (i j : Fin 2) :
    X.gamma z i j = g (X.map z) (X.columns z i) (X.columns z j) := by
  rw [gamma,gram_apply]
  rfl

theorem chi_apply (hz : z ∈ X.source) (i j : Fin 2) :
    X.chi z i j = g (X.map z)
      (h.metric.toSmoothMetric.vectorDerivative h.L (X.map z) (X.columns z i)) (X.columns z j) :=
  h.chi_apply (X.free_screen hz _) (X.free_screen hz _)

theorem form_positive (hz : z ∈ X.source) (v : Plane) (hv : v ≠ 0) : 0 < X.form z v v :=
  h.toTemporalSlab.spatial_positive ((h.screen_iff _ _).mp (X.free_screen hz v)).1
    ((map_ne_zero_iff _ (X.free_injective hz)).mpr hv)

theorem gamma_positive (hz : z ∈ X.source) : (X.gamma z).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    exact Matrix.IsSymm.ext fun i j => by rw [X.gamma_apply,X.gamma_apply,h.metric.symm]
  · intro v hv
    rw [star_trivial,gamma,gram,LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    exact X.form_positive hz _ ((map_ne_zero_iff _ basis.toBasis.equivFun.symm.injective).mpr hv)

theorem density_pos (hz : z ∈ X.source) : 0 < X.density z :=
  Real.sqrt_pos.mpr (X.gamma_positive hz).det_pos

end TransportedChart
end Curvature.Coarea
