import Curvature.Coulomb.Window.PathProducts
import Curvature.Elliptic.DifferenceQuotient.Flux
import Curvature.Recovery.LapseStep.Evolution

/-!
# Products with one square integrable factor

For Proposition `st:classical-lapse:jets`. Every term of `P = -2nk` and of
`Q = -∇²n + n (Ric - 2k²)` has factors from `g⁻¹` and n and at least one factor from the list
`k, Dk, Dg, D²g, Dn, D²n`. The rule "one listed factor in `H^m`, all others in `C_b^m`" only uses
six properties of the two classes of families. It is applied to uniformly bounded families and to
paths of every finite order in time.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Recovery.LapseStep

open Coulomb (Mat₃)
open Coulomb.Window (BoundedPath SobolevPath)
open RicciCoordinates (Γ part)
open Weighted (X)

/-- The rules for two classes of families of scalar functions on `ℝ³` with times in `J`, the
bounded coefficients `𝓑` and the square integrable factors `𝓗`. -/
structure Factors (J : Set ℝ) (𝓑 𝓗 : (ℝ → X → ℝ) → Prop) : Prop where
  congr : ∀ {u v : ℝ → X → ℝ}, 𝓗 u → (∀ t ∈ J, v t = u t) → 𝓗 v
  add : ∀ {u v : ℝ → X → ℝ}, 𝓗 u → 𝓗 v → 𝓗 fun t x => u t x + v t x
  scale : ∀ (c : ℝ) {u : ℝ → X → ℝ}, 𝓗 u → 𝓗 fun t x => c * u t x
  mul : ∀ {u v : ℝ → X → ℝ}, 𝓑 u → 𝓗 v → 𝓗 fun t x => u t x * v t x
  bounded : ∀ {u : ℝ → X → ℝ}, 𝓗 u → 𝓑 u
  deriv : ∀ (i : Fin 3) {u : ℝ → X → ℝ}, 𝓗 u → 𝓗 fun t => part i (u t)

namespace Factors

variable {J : Set ℝ} {𝓑 𝓗 : (ℝ → X → ℝ) → Prop} {u v : ℝ → X → ℝ}

theorem sub (F : Factors J 𝓑 𝓗) (hu : 𝓗 u) (hv : 𝓗 v) : 𝓗 fun t x => u t x - v t x :=
  F.congr (F.add hu (F.scale (-1) hv)) fun _ _ => funext fun _ => by ring

theorem neg (F : Factors J 𝓑 𝓗) (hu : 𝓗 u) : 𝓗 fun t x => -u t x :=
  F.congr (F.scale (-1) hu) fun _ _ => funext fun _ => by ring

theorem sum (F : Factors J 𝓑 𝓗) {w : Fin 3 → ℝ → X → ℝ} (h : ∀ c, 𝓗 (w c)) :
    𝓗 fun t x => ∑ c, w c t x :=
  F.congr (F.add (F.add (h 0) (h 1)) (h 2)) fun _ _ => funext fun _ => Fin.sum_univ_three _

variable {G K : ℝ → X → Mat₃} {n : ℝ → X → ℝ}

/-- The Christoffel symbols contract `g⁻¹` with `Dg`. -/
theorem christoffel (F : Factors J 𝓑 𝓗) (hB : ∀ i j, 𝓑 fun t x => (G t x)⁻¹ i j)
    (hD : ∀ p i j, 𝓗 fun t x => part p (G t) x i j) (c i j : Fin 3) :
    𝓗 fun t => Γ (G t) c i j :=
  F.scale (1/2) (F.sum fun l => F.mul (hB c l) (F.sub (F.add (hD i j l) (hD j i l)) (hD l i j)))

/-- The four summands of the coordinate Ricci tensor. -/
theorem ricci (F : Factors J 𝓑 𝓗) (hB : ∀ i j, 𝓑 fun t x => (G t x)⁻¹ i j)
    (hD : ∀ p i j, 𝓗 fun t x => part p (G t) x i j) (i j : Fin 3) :
    𝓗 fun t x => RicciCoordinates.ricci (G t) x i j :=
  have h := F.christoffel hB hD
  F.sub (F.add (F.sub (F.sum fun c => F.deriv c (h c i j)) (F.sum fun c => F.deriv i (h c c j)))
    (F.sum fun c => F.sum fun a => F.mul (F.bounded (h c c a)) (h a i j)))
    (F.sum fun c => F.sum fun a => F.mul (F.bounded (h c i a)) (h a c j))

/-- The rate `P = -2nk` of the metric. -/
theorem metric_rate (F : Factors J 𝓑 𝓗) (hn : 𝓑 n) (hK : ∀ i j, 𝓗 fun t x => K t x i j)
    (i j : Fin 3) : 𝓗 fun t x => -2 * n t x * K t x i j :=
  F.congr (F.scale (-2) (F.mul hn (hK i j))) fun _ _ => funext fun _ => mul_assoc _ _ _

/-- The rate `Q = -∇²n + n (Ric - 2k²)` of the second form. -/
theorem second_rate (F : Factors J 𝓑 𝓗) (hB : ∀ i j, 𝓑 fun t x => (G t x)⁻¹ i j) (hn : 𝓑 n)
    (hD : ∀ p i j, 𝓗 fun t x => part p (G t) x i j) (hK : ∀ i j, 𝓗 fun t x => K t x i j)
    (hN : ∀ p, 𝓗 fun t => part p (n t)) (i j : Fin 3) :
    𝓗 fun t => secondRate (G t) (K t) (n t) i j := by
  have h₁ := F.neg (F.sub (F.deriv i (hN j)) (F.sum fun c =>
    F.mul (F.bounded (F.christoffel hB hD c i j)) (hN c)))
  have h₂ := F.sum fun a => F.sum fun b => F.mul (F.bounded (hK j a)) (F.mul (hB a b) (hK i b))
  refine F.congr (F.add h₁ (F.mul hn (F.sub (F.ricci hB hD i j) (F.scale 2 h₂)))) fun t _ =>
    funext fun x => ?_
  simp only [secondRate, mul_assoc]

end Factors

/-- The rules hold for paths of a fixed order in time into every `C_b^m` and `H^m`, for families
with smooth members. -/
theorem path_factors (a b : ℝ) (r : ℕ∞) : Factors (Icc a b)
    (fun u => ∀ m, BoundedPath a b r m u)
    (fun u => (∀ t ∈ Icc a b, ContDiff ℝ ∞ (u t)) ∧ ∀ m, SobolevPath a b r m u) where
  congr hu he := ⟨fun t ht => he t ht ▸ hu.1 t ht, fun m => (hu.2 m).congr he⟩
  add hu hv := ⟨fun t ht => (hu.1 t ht).add (hv.1 t ht), fun m => (hu.2 m).add (hv.2 m)⟩
  scale c _ hu := ⟨fun t ht => contDiff_const.mul (hu.1 t ht), fun m =>
    (hu.2 m).linear (c • ContinuousLinearMap.id ℝ ℝ)⟩
  mul hu hv := ⟨fun t ht => (contDiff_infty.mpr fun m => (hu m).contDiff ht).mul (hv.1 t ht),
    fun m => SobolevPath.apply₂ (ContinuousLinearMap.mul ℝ ℝ) (hu m) (hv.2 m)⟩
  bounded hu m := (hu.2 (m + 2)).bounded fun t ht => (hu.1 t ht).continuous
  deriv i _ hu := ⟨fun t ht => Elliptic.DifferenceQuotient.coord_smooth (hu.1 t ht) i,
    fun m => (hu.2 (m + 1)).partial hu.1 i⟩

end Curvature.Recovery.LapseStep
