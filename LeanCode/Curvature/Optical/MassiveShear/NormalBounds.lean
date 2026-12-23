import Curvature.Optical.MassiveShear.Radial
import Curvature.Optical.MassiveShear.SlotBounds

/-!
# The sizes of the normal maps

For `st:a19-massive-shear:commutators`. The vectors `T,N` are orthonormal for the observer metric
and `L,B` are orthogonal of length `√2`. The rows of `C_a` and `C_Z` give the bounds of `|C_P|` and
`|C_Z|`, and the entries of `J_{Z,a}` have size at most `√2|r_Z| + 2|C_Z||C_P|`.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index)
open Chart (Form Lin)
open PhaseSlab (observer vsize)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ : A}

/-- The size of the array `C_P` with the entries `C_{e_a}e_j`, in the observer norm. -/
def normalSize (p : ℝ × M) (θ : A) : ℝ :=
  √(∑ a, screenSize P p θ (normalMap P p θ (P.somePair p θ a)) ^ 2)

/-- The size of `C_Z`, in the observer norm of its values. -/
def radialSize (p : ℝ × M) (θ : A) : ℝ := screenSize P p θ (normalMap P p θ (radial P θ p))

theorem screenSize_nonneg (F : (ℝ × E) →L[ℝ] (ℝ × E)) : 0 ≤ screenSize P p θ F :=
  Real.sqrt_nonneg _

theorem normalSize_nonneg : 0 ≤ normalSize P p θ := Real.sqrt_nonneg _
theorem radialSize_nonneg : 0 ≤ radialSize P p θ := Real.sqrt_nonneg _

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] {P} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

theorem somePair_pair : P.ScreenPair p θ (P.somePair p θ) := by
  obtain ⟨b,h⟩ := P.exists_frame hp hθ (PhaseSlab.observerBasis D p).orientation
  have he : ∃ e, P.ScreenPair p θ e := ⟨_,h.screenPair hp hθ⟩
  rw [PositivePhase.somePair,dif_pos he]
  exact he.choose_spec

theorem metric_normal (x y x' y' : ℝ) :
    D.metric p (x • D.T p + y • P.N p θ) (x' • D.T p + y' • P.N p θ) = -(x*x') + y*y' := by
  have hL := P.laws hp hθ
  have h₁ : D.metric p (D.T p) (D.T p) = -1 := hL.TT
  have h₂ : D.metric p (D.T p) (P.N p θ) = 0 := hL.TN
  have h₃ : D.metric p (P.N p θ) (D.T p) = 0 := hL.NT
  have h₄ : D.metric p (P.N p θ) (P.N p θ) = 1 := hL.NN
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h₁,h₂,h₃,h₄]
  ring

theorem vsize_normal (x y : ℝ) : vsize D p (x • D.T p + y • P.N p θ) ^ 2 = x^2 + y^2 := by
  have hL := P.laws hp hθ
  have h₁ : D.metric p (D.T p) (D.T p) = -1 := hL.TT
  have h₂ : D.metric p (D.T p) (P.N p θ) = 0 := hL.TN
  rw [PhaseSlab.vsize_sq D hp,PhaseSlab.observer_apply,metric_normal hp hθ]
  simp only [map_add,map_smul,smul_eq_mul,h₁,h₂]
  ring

theorem vsize_null (x y : ℝ) : vsize D p (x • P.L p θ + y • P.B p θ) ^ 2 = 2*(x^2 + y^2) := by
  have h : x • P.L p θ + y • P.B p θ = (x+y) • D.T p + (x-y) • P.N p θ := by
    change x • (D.T p + P.N p θ) + y • (D.T p - P.N p θ) = _
    module
  rw [h,vsize_normal hp hθ]
  ring

/-- The Lorentz product of normal vectors is bounded by the observer lengths. -/
theorem normal_pair_le (x y x' y' : ℝ) :
    |D.metric p (x • D.T p + y • P.N p θ) (x' • D.T p + y' • P.N p θ)| ≤
      vsize D p (x • D.T p + y • P.N p θ) * vsize D p (x' • D.T p + y' • P.N p θ) := by
  have hv (x y : ℝ) : 0 ≤ vsize D p (x • D.T p + y • P.N p θ) := Real.sqrt_nonneg _
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (hv _ _) (hv _ _))
  rw [mul_pow,vsize_normal hp hθ,vsize_normal hp hθ,metric_normal hp hθ]
  nlinarith [sq_nonneg (x*y'+y*x')]

theorem screenSize_sq {e : Index → ℝ × E} (h : P.ScreenPair p θ e)
    (F : (ℝ × E) →L[ℝ] (ℝ × E)) : screenSize P p θ F ^ 2 = ∑ j, vsize D p (F (e j)) ^ 2 := by
  rw [screenSize_eq hp hθ h,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- `|C_a e_j|² = k_P(a,e_j)² + Θ(a,e_j)²`. -/
theorem vsize_screen {a : ℝ × E} (ha : P.proj p θ a = a) (Y : ℝ × E) :
    vsize D p (normalMap P p θ a Y) ^ 2 =
      (P.jet p θ).eta a Y ^ 2 + (P.jet p θ).theta a Y ^ 2 := by
  have h : normalMap P p θ a Y =
      (-(P.jet p θ).eta a Y) • D.T p + (-(P.jet p θ).theta a Y) • P.N p θ := by
    rw [normalMap_screen hp hθ ha]
    module
  rw [h,vsize_normal hp hθ,neg_sq,neg_sq]

/-- `|C_P|² = |k_P|² + |Θ|²`. -/
theorem normalSize_sq : normalSize P p θ ^ 2 =
    P.size p θ (two (P.jet p θ).eta) ^ 2 + P.size p θ (two (P.jet p θ).theta) ^ 2 := by
  have h := somePair_pair (P := P) hp hθ
  have hs (S : Form (ℝ × E)) : P.size p θ (two S) ^ 2 =
      ∑ a, ∑ c, S (P.somePair p θ a) (P.somePair p θ c) ^ 2 := by
    rw [h.size_two hp hθ,Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [normalSize,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),hs,hs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [screenSize_sq hp hθ h,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => vsize_screen hp hθ (h.fix hp hθ a) _

/-- `|C_P| ≤ |k_P| + |Θ|`. -/
theorem normalSize_le : normalSize P p θ ≤
    P.size p θ (two (P.jet p θ).eta) + P.size p θ (two (P.jet p θ).theta) := by
  have h₁ := P.size_nonneg (p := p) (θ := θ) (two (P.jet p θ).eta)
  have h₂ := P.size_nonneg (p := p) (θ := θ) (two (P.jet p θ).theta)
  refine le_of_sq_le_sq ?_ (add_nonneg h₁ h₂)
  rw [normalSize_sq hp hθ]
  nlinarith

/-- `|C_Z|² = (b²/2)(|κ̄+κ+d_P log n-ζ|² + |ζ|²)`. -/
theorem radialSize_sq : radialSize P p θ ^ 2 = P.b p θ ^ 2 / 2 *
    (P.size p θ (one ((P.jet p θ).U + ((P.jet p θ).kappa + (P.jet p θ).v - (P.jet p θ).zeta))) ^ 2 +
      P.size p θ (one (P.jet p θ).zeta) ^ 2) := by
  have h := somePair_pair (P := P) hp hθ
  have hs (a : (ℝ × E) →L[ℝ] ℝ) : P.size p θ (one a) ^ 2 =
      ∑ c, a (P.somePair p θ c) ^ 2 := by
    rw [h.size_one hp hθ,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [radialSize,screenSize_sq hp hθ h,hs,hs,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  set Y := P.somePair p θ j
  have hn : normalMap P p θ (radial P θ p) Y =
      (P.b p θ / 2 * (-(P.jet p θ).U Y - ((P.jet p θ).kappa Y + (P.jet p θ).v Y -
        (P.jet p θ).zeta Y))) • P.L p θ + (-(P.b p θ / 2 * (P.jet p θ).zeta Y)) • P.B p θ := by
    rw [normalMap_null hp hθ]
    module
  rw [hn,vsize_null hp hθ]
  change _ = _ * (((P.jet p θ).U Y + ((P.jet p θ).kappa Y + (P.jet p θ).v Y -
    (P.jet p θ).zeta Y)) ^ 2 + _)
  ring

/-- `|C_Z| ≤ (b/√2)(|κ̄| + |κ+d_P log n-ζ| + |ζ|)`. -/
theorem radialSize_le : radialSize P p θ ≤ P.b p θ / √2 *
    (P.size p θ (one (P.jet p θ).U) +
      P.size p θ (one ((P.jet p θ).kappa + (P.jet p θ).v - (P.jet p θ).zeta)) +
        P.size p θ (one (P.jet p θ).zeta)) := by
  set u := P.size p θ (one (P.jet p θ).U)
  set w := P.size p θ (one ((P.jet p θ).kappa + (P.jet p θ).v - (P.jet p θ).zeta))
  set z := P.size p θ (one (P.jet p θ).zeta)
  have hu : 0 ≤ u := P.size_nonneg _
  have hw : 0 ≤ w := P.size_nonneg _
  have hz : 0 ≤ z := P.size_nonneg _
  have hb := (P.b_pos hp hθ).le
  have hs : P.size p θ (one ((P.jet p θ).U +
      ((P.jet p θ).kappa + (P.jet p θ).v - (P.jet p θ).zeta))) ≤ u + w := by
    rw [map_add]
    exact P.size_add _ _
  refine le_of_sq_le_sq ?_ (mul_nonneg (div_nonneg hb (Real.sqrt_nonneg _)) (by positivity))
  rw [radialSize_sq hp hθ,mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₁ := pow_le_pow_left₀ (P.size_nonneg _) hs 2
  nlinarith [mul_nonneg (add_nonneg hu hw) hz]

/-- The entries of `J_{Z,a}` have size at most `√2|r_Z| + 2|C_Z||C_P|`. -/
theorem JZ_le : arrayLength (fun a c j => D.metric p (P.somePair p θ c)
      (JZ P p θ (P.somePair p θ a) (P.somePair p θ j))) ≤
    √2 * P.size p θ (one (rZ P p θ)) + 2 * radialSize P p θ * normalSize P p θ := by
  have h := somePair_pair (P := P) hp hθ
  set e := P.somePair p θ with he
  let ρ : Index → ℝ := fun c => rZ P p θ (e c)
  let u : Index → ℝ := fun c => vsize D p (normalMap P p θ (radial P θ p) (e c))
  let w : Index → Index → ℝ := fun a c => vsize D p (normalMap P p θ (e a) (e c))
  have hradial (Y : ℝ × E) : ∃ x y : ℝ,
      normalMap P p θ (radial P θ p) Y = x • D.T p + y • P.N p θ :=
    ⟨-(P.b p θ * (P.jet p θ).kappa Y),-(P.b p θ * ((P.jet p θ).kappa Y - (P.jet p θ).zeta Y)),by
      rw [normalMap_radial hp hθ]
      module⟩
  have hscreen (a : Index) (Y : ℝ × E) : ∃ x y : ℝ,
      normalMap P p θ (e a) Y = x • D.T p + y • P.N p θ :=
    ⟨-(P.jet p θ).eta (e a) Y,-(P.jet p θ).theta (e a) Y,by
      rw [normalMap_screen hp hθ (h.fix hp hθ a)]
      module⟩
  have h₁ (a c j : Index) : |D.metric p (normalMap P p θ (radial P θ p) (e c))
      (normalMap P p θ (e a) (e j))| ≤ w a j * u c := by
    obtain ⟨x,y,hx⟩ := hradial (e c)
    obtain ⟨x',y',hx'⟩ := hscreen a (e j)
    have := normal_pair_le (P := P) hp hθ x y x' y'
    rw [← hx,← hx',mul_comm] at this
    exact this
  have h₂ (a c j : Index) : |-D.metric p (normalMap P p θ (e a) (e c))
      (normalMap P p θ (radial P θ p) (e j))| ≤ w a c * u j := by
    obtain ⟨x,y,hx⟩ := hscreen a (e c)
    obtain ⟨x',y',hx'⟩ := hradial (e j)
    have := normal_pair_le (P := P) hp hθ x y x' y'
    rw [← hx,← hx'] at this
    rwa [abs_neg]
  have hu : √(∑ c, u c ^ 2) = radialSize P p θ := by
    rw [radialSize,screenSize_eq hp hθ h]
  have hw : √(∑ a, ∑ c, w a c ^ 2) = normalSize P p θ := by
    rw [normalSize]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [screenSize_sq hp hθ h]
  have h₀ : arrayLength (fun a c j : Index => ρ j * D.metric p (e c) (e a) -
      ρ c * D.metric p (e a) (e j)) = √2 * P.size p θ (one (rZ P p θ)) := by
    rw [h.size_one hp hθ,arrayLength,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    simp only [h.pair,Fin.sum_univ_two]
    change _ = 2 * (ρ 0 ^ 2 + ρ 1 ^ 2)
    simp
    ring
  have hsum : (fun a c j => D.metric p (e c) (JZ P p θ (e a) (e j))) = fun a c j =>
      (ρ j * D.metric p (e c) (e a) - ρ c * D.metric p (e a) (e j)) +
        (D.metric p (normalMap P p θ (radial P θ p) (e c)) (normalMap P p θ (e a) (e j)) +
          -D.metric p (normalMap P p θ (e a) (e c)) (normalMap P p θ (radial P θ p) (e j))) := by
    funext a c j
    rw [JZ_entries hp hθ (h.fix hp hθ a) (h.fix hp hθ c) (h.fix hp hθ j)]
    ring
  rw [hsum]
  refine (arrayLength_add _ _).trans ?_
  rw [h₀]
  refine add_le_add le_rfl ((arrayLength_add _ _).trans ?_)
  have h₃ := (arrayLength_mono h₁).trans (arrayLength_mul w u).le
  have h₄ := (arrayLength_mono h₂).trans (arrayLength_mul' w u).le
  rw [hu,hw] at h₃ h₄
  linarith

end Curvature.Optical.MassiveShear
