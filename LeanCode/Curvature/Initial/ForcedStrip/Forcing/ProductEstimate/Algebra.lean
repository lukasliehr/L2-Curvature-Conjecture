import Curvature.Initial.ForcedStrip.Forcing.Products

/-!
# Isolating the leading derivative before the spatial product estimates

Lemma 49.16 (`st:initial-angular:r-forcing`), part 4. The single
derivative -Nh uses the second norm in space. It cancels here
before any triangle inequality, leaving the occurrence of Nh
multiplied by the mean curvature.
-/

noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing.ProductEstimate

private theorem remove {L h A b q m L' h' A' b' m' B' C' E' : ℝ} :
    Products.strong L h A b q m L' h' A' b' m' B' C' E' + h' =
      2 * L' * A + 2 * L * A' -
      (L' * b + L * b') * q - ((L' * m + L * m') * h + L * m * h') +
      2 * B' + 2 * C' + 2 * E' := by
  unfold Products.strong
  ring

def cost (h A b q m h' A' b' m' B' C' E' : ℝ) :=
  2 * (4 * q) * A + 2 * 2 * A' +
    (4 * q * b + 2 * b') * q + ((4 * q * m + 2 * m') * h + 2 * m * h') +
    2 * B' + 2 * C' + 2 * E'

theorem cost_bound {L h A b q m L' h' A' b' m' B' C' E' : ℝ}
    {H₀ A₀ b₀ m₀ H₁ A₁ b₁ m₁ B₁ C₁ E₁ : ℝ}
    (hL : |L| ≤ 2) (hl : |L'| ≤ 4 * |q|) (hh : |h| ≤ H₀) (ha : |A| ≤ A₀)
    (hb : |b| ≤ b₀) (hm : |m| ≤ m₀) (hh' : |h'| ≤ H₁) (ha' : |A'| ≤ A₁)
    (hb' : |b'| ≤ b₁) (hm' : |m'| ≤ m₁)
    (hB : |B'| ≤ B₁) (hC : |C'| ≤ C₁) (hE : |E'| ≤ E₁) :
    |Products.strong L h A b q m L' h' A' b' m' B' C' E' + h'| ≤
      cost H₀ A₀ b₀ |q| m₀ H₁ A₁ b₁ m₁ B₁ C₁ E₁ := by
  rw [remove]
  have hu {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a*b| ≤ c*d := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hv : |(2:ℝ)| ≤ 2 := by norm_num
  have hw {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a+b| ≤ c+d :=
    (abs_add_le ..).trans (add_le_add ha hb)
  have h₀ := hw (hu (hu hv hl) ha) (hu (hu hv hL) ha')
  have h₁ := hu (hw (hu hl hb) (hu hL hb')) (le_refl |q|)
  have h₃ := hw (hu (hw (hu hl hm) (hu hL hm')) hh) (hu (hu hL hm) hh')
  have hs := (abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add h₀ h₁)) h₃)
  exact hw (hw (hw hs (hu hv hB)) (hu hv hC)) (hu hv hE)

set_option maxHeartbeats 650000

/-- Group products according to which factor has a uniform leaf
second norm. Here z and dz are the acceleration and its derivative. -/
theorem group {M b t q D u K db dt dD dK z dz R : ℝ}
    (hM : 0 ≤ M) (hb : 0 ≤ b) (ht : 0 ≤ t) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hu : 0 ≤ u) (hK : 0 ≤ K) (hdb : 0 ≤ db) (hdt : 0 ≤ dt) (hdD : 0 ≤ dD)
    (hdK : 0 ≤ dK) (hR : 0 ≤ R)
    (hz' : z ≤ 2*b) (hdz' : dz ≤ 2*db + 4*q*b) :
    let l := b + q + t + K
    let B := dt + dK + db + l^2
    cost (M*b) (t*M*b) (3*D) q (3*t) (u*b + M*db)
      (dt*M*b + t*u*b + t*M*db) (3*dD) (3*dt) (3*(dt*D) + 3*(t*dD))
      (dK*z*M + K*dz*M + K*z*u) (dK*u + K*z*u + K*R) ≤
      128 * ((D + u) * B + l * (M * B + dD + R)) := by
  intro l B
  calc
    _ ≤ cost (M*b) (t*M*b) (3*D) q (3*t) (u*b + M*db)
        (dt*M*b + t*u*b + t*M*db) (3*dD) (3*dt) (3*(dt*D) + 3*(t*dD))
        (dK*(2*b)*M + K*(2*db + 4*q*b)*M + K*(2*b)*u)
        (dK*u + K*(2*b)*u + K*R) := by
      unfold cost
      gcongr
    _ ≤ _ := by
      unfold cost B l
      rw [← sub_nonneg]
      ring_nf
      positivity

end Curvature.Initial.ForcedStrip.Forcing.ProductEstimate
