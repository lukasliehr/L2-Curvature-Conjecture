import Curvature.Aggregation.PreparedPair.SpatialAngles
import Curvature.Optical.HessianProjection.Lengths

/-!
# The spatial symbol for two functions

The table of Lemma `st:fd137-2:spatial-monomials` for two arbitrary smooth optical functions `u, u'`
on a slab with `Tu = |∇u| > 0` and `Tu' = |∇u'| > 0`, at a point where the normals differ. The
arrays contain the components of the coefficients in any orthonormal frame of the tangent space of
the slice. For real functions `F` and `G` the product `FM` is the sum of the same eleven full
contractions as for two angles.
-/

open Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.PreparedPair

open CapInputs
open Coarea (NullSetting)
open Dispersive.Rays (scalar)
open Optical Optical.AngularGeometry
open Optical.HessianProjection (alpha jet jet_laws lapseGradient)
open Optical.HessianProjection.Second (matched pairX_rules secondM secondX second_spatial)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t u u' : M → ℝ} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    (h' : NullSetting (V := V) I g J t P j u')

/-! ### Frames of the slice -/

/-- A vector tangent to the slice is the sum of its components in any orthonormal frame. -/
theorem slice_frame_sum {p : M} {e : Fin 3 → TangentSpace I p}
    (he : HessianProjection.SliceFrame h p e) {X : TangentSpace I p}
    (hX : mvfderiv I t p X = 0) : X = ∑ i, g p X (e i) • e i := by
  obtain ⟨c,hc,hs⟩ := HessianProjection.exists_frame h p
  have key (U W : TangentSpace I p →L[ℝ] ℝ) : ∑ a, U (e a) * W (e a) = ∑ a, U (c a) * W (c a) := by
    have h₁ := he.square h hc (U + W)
    have h₂ := he.square h hc U
    have h₃ := he.square h hc W
    simp only [Fin.sum_univ_three,add_apply] at h₁ h₂ h₃ ⊢
    linear_combination (1/2:ℝ) * h₁ - (1/2:ℝ) * h₂ - (1/2:ℝ) * h₃
  let Y : TangentSpace I p := ∑ i, g p X (e i) • e i
  have hY : mvfderiv I t p Y = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,he.tangent,smul_zero]
  have h₁ (Z : TangentSpace I p) : g p X Z = g p Y Z := by
    have h₂ : g p X Z = ∑ a, g p X (c a) * g p Z (c a) := by
      conv_lhs => rw [hs X hX]
      simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun a _ => congrArg _ (h.metric.symm p _ _)
    have h₃ : g p Y Z = ∑ a, g p X (e a) * g p Z (e a) := by
      simp only [Y,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun a _ => congrArg _ (h.metric.symm p _ _)
    rw [h₂,h₃,key]
  by_contra hn
  have h₄ : X - Y ≠ 0 := sub_ne_zero.mpr hn
  have h₅ : mvfderiv I t p (X - Y) = 0 := by rw [map_sub,hX,hY,sub_zero]
  refine (h.toTemporalSlab.spatial_positive h₅ h₄).ne' ?_
  have h₆ (Z : TangentSpace I p) : g p (X - Y) Z = 0 := by
    rw [map_sub,sub_apply,h₁,sub_self]
  exact h₆ _

/-! ### Arrays -/

/-- The fields `τ, χ, d, ζ, α, k, k₁` of an optical function at a point, as covariant tensors. The
screen tensors are extended by projection. -/
def phaseTensor (p : M) : (C : CapField) → E [×C.rank]→L[ℝ] ℝ
  | .tau => scalar E (h.tau p)
  | .chi => two (jet h p).chi
  | .d => scalar E (jet h p).d
  | .zeta => one (jet h p).zeta
  | .alpha => one (V := E) (g p (alpha h p))
  | .k => two (jet h p).k
  | .k₁ => one (jet h p).kappa

/-- The outside coefficients `k` and `ℓ = ∇log n` of the slab at a point. -/
def lapseTensor (p : M) : (K : OutsideField) → E [×K.rank]→L[ℝ] ℝ
  | .k => two (jet h p).k
  | .acc => one (V := E) (g p (lapseGradient h p))

/-- The components of a covariant tensor in a frame. -/
def frameSlots {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (e : Fin 3 → W) {r : ℕ}
    (T : W [×r]→L[ℝ] ℝ) : Slots r := WithLp.toLp 2 fun I => (T fun i => e (I i) : ℂ)

/-- The metric, the normals, the coefficients and `X' = (d_{P'}G)^♯` for two functions. -/
def functionPoint (G : M → ℝ) (p : M) : SpatialPoint E where
  g := g p
  N := h.N p
  N' := h'.N p
  chi := (jet h p).chi
  zeta := (jet h p).zeta
  d := (jet h p).d
  chi' := (jet h' p).chi
  tau' := h'.tau p
  d' := (jet h' p).d
  k := (jet h p).k
  acc := lapseGradient h p
  X := secondX h' G p

variable {h h'}

/-- **Lemma `st:fd137-2:spatial-monomials`**, the table for two arbitrary optical functions. In any
orthonormal frame of the tangent space of the slice, the product of `F` with the scalar `M` of `G`
is a combination of the eleven full contractions of `SpatialTerm`. -/
theorem function_table (ho : h.Optical) (ho' : h'.Optical) {p : M} (hN : h.N p ≠ h'.N p)
    {e : Fin 3 → TangentSpace I p} (he : HessianProjection.SliceFrame h p e) (F G : M → ℝ) :
    ((F p * secondM h h' G p : ℝ) : ℂ) = ∑ t : SpatialTerm, (t.coeff : ℂ) *
      t.contraction.toContraction.value
        (t.monomial.value (fun u v => g p u v) (fun u i => g p u (e i)) (h.N p) (h'.N p))
        (fieldProduct (fun C => frameSlots (W := E) e (phaseTensor h p C)) (scalarSlots (F p))
          t.first)
        (fieldProduct (fun C => frameSlots (W := E) e (phaseTensor h' p C))
          (frameSlots (W := E) e (one (V := E) (g p (secondX h' G p)))) t.second)
        (outsideTensor (fun K => frameSlots (W := E) e (lapseTensor h p K)) t.outside) := by
  have hX : mvfderiv I t p (secondX h' G p) = 0 := by
    have h₁ : g p (secondX h' G p) (h.T p) = 0 := (pairX_rules (W := E) (jet_laws h ho p)
      (jet_laws h' ho' p) (matched h h' p) (mvfderiv I G p)).2.2.2.2.2.1
    exact (h.T_perp_iff p _).mp ((h.metric.symm p _ _).trans h₁)
  have hs : secondM h h' G p = (functionPoint h h' G p).symbol :=
    (second_spatial h h' G p ho ho' hN).2
  rw [hs]
  exact (functionPoint h h' G p).symbol_value (c := e)
    ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
      fun _ => rfl⟩ (slice_frame_sum h he (h.N_tangent p)) (slice_frame_sum h he (h'.N_tangent p))
        (slice_frame_sum h he hX) (fun _ => rfl) fun _ => rfl

end Curvature.Aggregation.PreparedPair
