import Curvature.Optical.Bootstrap.Frame.Ordinary
import Curvature.Strategy.Provisional.CapMetric

/-!
# Ordinary cap norms and the graph frame

Lemma `st:fd152-2:cap-energy`. The norms of `χ`, `ζ` and `Bb` are rows of the cap bounds. The strong
resolution of the heat calculus bounds the norms of `d_Pτ` and `μ` by their heat sums. The covariant
derivative of the frame `γ^{-1/2}∂_y` has length `(2γ^{ij}Γ_iΓ_j)^{1/2}` in terms of its rotation
coefficients, and these are controlled in `L² ∩ L⁴` by their norm of order one half.
-/

open Filter MeasureTheory Set Matrix
open scoped Curvature.Optical.Slab ContDiff ENNReal Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Heat.Plane (Comparable)
open Optical
open Optical.Bootstrap (Root.frame Root.leaf)
open Optical.InitialCap (areaNorm heatBlocks)
open Optical.NormalData (Sign)
open Sharp.Frame (Leaf frameLength)

set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

/-! ### The heat series -/

section Heat
attribute [local instance] InnerProductSpace.complexToReal
open scoped Sharp.Frame.Leaf
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {K : ℝ} {M : ℝ≥0∞} (p : Profiles)

/-- Strong resolution of the heat calculus of a leaf on arrays. -/
theorem heat_resolution (L : Leaf K M) {r : ℕ} (v : Heat.Parameter.Lists r) :
    HasSum (fun j => Bootstrap.Blocks.output p L v j) v := by
  have h := ((p.real_sum ((L.bundle r).realForm L.P) ((Heat.Parameter.S L r).symm v)).1).mapL
    (Heat.Parameter.S L r : _ →L[ℝ] Heat.Parameter.Lists r)
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

/-- The area norm of a tensor is at most the square root of the comparison constant times its heat
sum. -/
theorem area_heat (P : Comparable K) {a b : ℕ} (F : Sharp.X → Tensor Sharp.X a b) :
    areaNorm P 2 F ≤ ENNReal.ofReal √K * heatBlocks p (Root.leaf P) F := by
  by_cases h : MemLp ((Root.leaf P).list F) 2 (Root.leaf P).P.μ
  · rw [heatBlocks,dif_pos h,InitialCap.area_list]
    refine (Sharp.Frame.leaf_two P _).1.trans (mul_le_mul_right ?_ _)
    rw [InitialCap.read_class (Root.leaf P) h,
      ← Lp.enorm_toLp ((InitialCap.mem_area P _).mp h)]
    exact (heat_resolution p (Root.leaf P) _).enorm_le_of_bounded ENNReal.summable.hasSum
      fun _ => le_rfl
  · rw [heatBlocks,dif_neg h,ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr P.pos)).ne']
    exact le_top

end Heat

/-! ### Change of the comparison constant -/

section Change
variable {K K' : ℝ} {P : Comparable K} {Q : Comparable K'}

theorem plane_ext (h : ∀ y, P.matrix y = Q.matrix y) : P.g = Q.g := funext fun y => by
  rw [← InitialCap.form_matrix P,← InitialCap.form_matrix Q,h]

theorem areaNorm_change (h : P.g = Q.g) (q : ℝ≥0∞) {r : ℕ} (F : Bootstrap.Field r) :
    areaNorm P q F = areaNorm Q q F := Bootstrap.endpoint_change P Q h F q

theorem frameNorm_change (h : P.g = Q.g) (q : ℝ≥0∞) :
    eLpNorm (frameLength P (Root.frame P)) q P.μ =
      eLpNorm (frameLength Q (Root.frame Q)) q Q.μ := by
  rcases P with ⟨_,g,_,_,_⟩
  rcases Q with ⟨_,g',_,_,_⟩
  change g = g' at h
  subst g'
  rfl

end Change

/-! ### The two bounds -/

/-- The seven ordinary norms of a cap: `χ`, `ζ` in `L² ∩ L⁴` and `d_Pτ`, `μ`, `Bb` in `L²`. -/
def capEnergy {u : Initial.Inversion.Seed} {θ : Sphere} {c K : ℝ} (s : InitialCap.Section u θ c)
    (R : InitialCap.Arrays) (P : Comparable K) : ℝ≥0∞ :=
  areaNorm P 2 (s.bilinear (R.chi θ)) + areaNorm P 4 (s.bilinear (R.chi θ)) +
    areaNorm P 2 (s.covector (R.zeta θ)) + areaNorm P 4 (s.covector (R.zeta θ)) +
      areaNorm P 2 (s.covector fun x => R.dP θ x (R.tau θ)) + areaNorm P 2 (s.scalar (R.M θ)) +
        areaNorm P 2 (s.scalar (R.H θ))

theorem capEnergy_change {u : Initial.Inversion.Seed} {θ : Sphere} {c K K' : ℝ}
    (s : InitialCap.Section u θ c) (R : InitialCap.Arrays) {P : Comparable K} {Q : Comparable K'}
    (h : P.g = Q.g) : capEnergy s R P = capEnergy s R Q := by
  simp only [capEnergy,areaNorm_change h]

private theorem sum_split (x₁ x₂ x₃ x₄ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : ℝ≥0∞) :
    x₁ + x₂ + x₃ + x₄ ≤ (f₁ + (x₁ + x₂)) + f₂ + f₃ + (f₄ + (x₃ + x₄)) + f₅ + f₆ + f₇ + f₈ :=
  (le_self_add (b := f₁ + f₂ + f₃ + f₄ + f₅ + f₆ + f₇ + f₈)).trans_eq (by ring)

theorem FaceCapRows.energy {u : Initial.Inversion.Seed} {θ : Sphere} {c K B : ℝ}
    {s : InitialCap.Section u θ c} {R : InitialCap.Arrays} {P : Comparable K} {p : Profiles}
    (hB : 0 ≤ B) (h : FaceCapRows s R P p (ENNReal.ofReal B)) :
    capEnergy s R P ≤ ENNReal.ofReal ((1 + √K) * B) := by
  have hs : 1 ≤ √K := Real.one_le_sqrt.mpr P.one_le
  have h₁ : areaNorm P 2 (s.bilinear (R.chi θ)) + areaNorm P 4 (s.bilinear (R.chi θ)) +
      areaNorm P 2 (s.covector (R.zeta θ)) + areaNorm P 4 (s.covector (R.zeta θ)) ≤
        ENNReal.ofReal B :=
    (sum_split ..).trans h.fields
  have h₂ : areaNorm P 2 (s.covector fun x => R.dP θ x (R.tau θ)) +
      areaNorm P 2 (s.scalar (R.M θ)) + areaNorm P 2 (s.scalar (R.H θ)) ≤
        ENNReal.ofReal √K * ENNReal.ofReal B := by
    refine le_trans ?_ (mul_le_mul_right (le_self_add.trans h.incoming) _)
    rw [mul_add,mul_add]
    refine add_le_add (add_le_add (area_heat p P _) (area_heat p P _)) ?_
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hs)
  calc capEnergy s R P = (areaNorm P 2 (s.bilinear (R.chi θ)) +
          areaNorm P 4 (s.bilinear (R.chi θ)) + areaNorm P 2 (s.covector (R.zeta θ)) +
            areaNorm P 4 (s.covector (R.zeta θ))) +
        (areaNorm P 2 (s.covector fun x => R.dP θ x (R.tau θ)) +
          areaNorm P 2 (s.scalar (R.M θ)) + areaNorm P 2 (s.scalar (R.H θ))) := by
        rw [capEnergy]
        ring
    _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add hB (by positivity)]
        congr 1
        ring)

/-- The covariant derivative of the frame of a cap in `L² ∩ L⁴` of the area. -/
theorem frame_energy {K C a : ℝ} (P : Comparable K) (hK : C ≤ K) (h₀ : 0 ≤ a) (h₁ : a ≤ 1)
    (h : Bootstrap.Root.coordinate P ≤ ENNReal.ofReal (C * a)) :
    eLpNorm (frameLength P (Root.frame P)) 2 P.μ + eLpNorm (frameLength P (Root.frame P)) 4 P.μ ≤
      ENNReal.ofReal (Bootstrap.initialCost K * a) :=
  le_add_self.trans (Bootstrap.Root.initial_bound P ⟨h₀,h₁⟩
    (h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK h₀))))

/-- **Lemma** `st:fd152-2:cap-energy`. For labels of comparison D with the cap bounds at `(a,C)`,
`a ≤ 1`, the norms `‖χ,ζ‖_{L²∩L⁴(dA₀)} + ‖d_Pτ,μ,Bb‖_{L²(dA₀)}` and `‖∇^P f‖_{L²∩L⁴(dA₀)}` of the
graph frame f are at most `C'a` on every cap. The plane `P` carries the metric `γ_g(0)` with any
comparison constant, and `C'` depends on D and C alone. -/
theorem cap_energy {D C : ℝ} (hD : 1 ≤ D) (hC : 1 ≤ C) : ∃ C' : ℝ, 0 < C' ∧
    ∀ {S Λ a : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}
      (L : PrefixLabels h o) {p : Profiles}, a ≤ 1 → L.Comparison D →
      CapBounds L.toLabelCharts p a C → ∀ (σ : Sign) (θ : Sphere) (c : ℝ) {K : ℝ}
        (P : Comparable K), (∀ y, P.matrix y = (L.graphChart σ θ).sectionMatrix (0,(c,y))) →
        capEnergy (L.capSection σ θ c) (capArrays T σ) P ≤ ENNReal.ofReal (C' * a) ∧
        eLpNorm (frameLength P (Root.frame P)) 2 P.μ +
          eLpNorm (frameLength P (Root.frame P)) 4 P.μ ≤ ENNReal.ofReal (C' * a) := by
  have hK : 1 ≤ max D C := hD.trans (le_max_left _ _)
  have hC₀ := zero_lt_one.trans_le hC
  have hc : 0 < Bootstrap.initialCost (max D C) := by
    have hp := zero_lt_one.trans_le hK
    have hs := Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range
    rw [Bootstrap.initialCost,Bootstrap.Root.twoCost,Bootstrap.Root.fourCost]
    positivity
  refine ⟨(1 + √D) * C + Bootstrap.initialCost (max D C),by positivity,?_⟩
  intro S Λ a T h o L p ha H B σ θ c K P hP
  have h₀ := B.nonneg
  have hB₀ : 0 ≤ C * a := mul_nonneg hC₀.le h₀
  constructor
  · have hg : P.g = (H.graphPlane σ θ c).g :=
      plane_ext fun y => (hP y).trans (H.graphPlane_matrix σ θ c y).symm
    rw [capEnergy_change _ _ hg]
    refine ((B.rows σ θ c _ (H.graphPlane_matrix σ θ c)).energy hB₀).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc,add_mul ((1 + √D) * C)]
    exact le_add_of_nonneg_right (mul_nonneg hc.le h₀)
  · have hq : (L.graphChart σ θ).Comparison (max D C) := fun t ht q v =>
      ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le hD) (le_max_left _ _))
        (by positivity)).trans (H.graph σ θ t ht q v).1,(H.graph σ θ t ht q v).2.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
    let Q := (L.graphChart σ θ).capPlane hK hq c
    have hQ : ∀ y, Q.matrix y = (L.graphChart σ θ).sectionMatrix (0,(c,y)) :=
      (L.graphChart σ θ).capPlane_matrix hK hq c
    have hg : P.g = Q.g := plane_ext fun y => (hP y).trans (hQ y).symm
    rw [frameNorm_change hg,frameNorm_change hg]
    refine (frame_energy Q (le_max_right D C) h₀ ha (B.rows σ θ c Q hQ).graph).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h₀

end Curvature.Strategy.Provisional
