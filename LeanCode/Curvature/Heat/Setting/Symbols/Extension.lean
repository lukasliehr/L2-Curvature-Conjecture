import Curvature.Heat.Setting.Symbols.Basic

/-!
# The finite-limit extension

Every continuous real function on the half-line with finite limit
defines a symbol, uniquely determined by its finite values. The
extension and its inverse preserve the algebra operations.
-/

open Set Filter
open scoped Topology
noncomputable section

namespace Curvature.Heat

namespace Symbol

def make (g : ℝ → ℝ) (L : ℝ) (hc : ContinuousOn g (Ici 0))
    (hl : Tendsto g atTop (𝓝 L)) : Symbol where
  toFun r := if r = infinity then L else g (spectral r)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : r = infinity
    · subst r
      rw [continuousAt_iff_punctured_nhds,if_pos rfl]
      exact (hl.comp spectral_tendsto).congr'
        ((show ∀ᶠ y in 𝓝[≠] infinity, y ≠ infinity from self_mem_nhdsWithin).mono fun _ hy => (if_neg hy).symm)
    · have h : ContinuousAt (g ∘ spectral) r :=
        (hc (spectral r) (spectral_nonneg hr)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨(spectral_continuousAt hr).tendsto,
            (eventually_ne_nhds hr).mono fun _ hy => spectral_nonneg hy⟩)
      exact h.congr_of_eventuallyEq
        ((eventually_ne_nhds hr).mono fun _ hy => if_neg hy)

variable (g : ℝ → ℝ) (L : ℝ) (hc : ContinuousOn g (Ici 0)) (hl : Tendsto g atTop (𝓝 L))

theorem make_val {a : ℝ} (ha : 0 ≤ a) : val (make g L hc hl) a = g a := by
  have hn : point a ≠ infinity := fun h => (point_pos a).ne' (congrArg Subtype.val h)
  simp [val,make,hn,spectral_point ha]

@[simp] theorem make_limit : limit (make g L hc hl) = L := by simp [limit,make]

theorem make_apply {r : Y} (hr : 0 < (r : ℝ)) :
    make g L hc hl r = g ((r : ℝ)⁻¹-1) := by
  have hn : r ≠ infinity := fun h => hr.ne' (congrArg Subtype.val h)
  simp [make,hn,spectral]

theorem norm_make : ‖make g L hc hl‖ = ⨆ a : Ici (0:ℝ), |g a| := by
  rw [norm_eq]
  exact iSup_congr fun a => congrArg (|·|) (make_val g L hc hl a.property)

theorem make_val_limit (u : Symbol) :
    make (val u) (limit u) (continuous_val u).continuousOn (tendsto_val u) = u :=
  Symbol.ext fun _ ha => make_val _ _ _ _ ha

theorem make_eq_iff (u : Symbol) :
    make g L hc hl = u ↔ ∀ a, 0 ≤ a → g a = val u a := by
  refine ⟨fun h a ha => h ▸ (make_val g L hc hl ha).symm,fun h => ?_⟩
  exact Symbol.ext fun a ha => (make_val g L hc hl ha).trans (h a ha)

theorem make_resolvent (hc' : ContinuousOn (fun a : ℝ => (1+a)⁻¹) (Ici 0))
    (hl' : Tendsto (fun a : ℝ => (1+a)⁻¹) atTop (𝓝 0)) :
    make (fun a : ℝ => (1+a)⁻¹) 0 hc' hl' = coord :=
  (make_eq_iff _ _ _ _ _).mpr fun _ ha => (coord_val ha).symm

/-- A compactly supported profile on the half-line. -/
def cutoff (g : ℝ → ℝ) (hc : ContinuousOn g (Ici 0)) (hz : ∀ᶠ a in atTop, g a = 0) : Symbol :=
  make g 0 hc (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm))

theorem cutoff_val (hc : ContinuousOn g (Ici 0)) (hz : ∀ᶠ a in atTop, g a = 0)
    {a : ℝ} (ha : 0 ≤ a) : val (cutoff g hc hz) a = g a := make_val _ _ _ _ ha

end Symbol
end Curvature.Heat
