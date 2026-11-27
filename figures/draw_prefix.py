"""Prefix identity in a group whose two endpoint counts are 1 and 5."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

out = Path(__file__).resolve().parents[1] / "paper" / "figures"
out.mkdir(exist_ok=True)
fig, ax = plt.subplots(figsize=(4.65, 1.89), layout="constrained")
for row, (label, count) in enumerate([("$p(1)$", 1), ("$p(3)$", 3), ("$p(5)$", 5)]):
    y = 2 - row
    ax.text(.28, y, label, ha="right", va="center", fontsize=10)
    for i in range(1, 7):
        ax.add_patch(Rectangle((i - .40, y - .28), .80, .56,
                               facecolor="#37627b" if i <= count else "white",
                               edgecolor="#65707a", linewidth=.8))
for i, coeff in enumerate(["0", "-1", "-1", "+1", "+1", "0"], 1):
    ax.text(i, 2.66, str(i), ha="center", va="center", fontsize=9)
    ax.text(i, -.79, f"${coeff}$", ha="center", va="center", fontsize=10,
            color="#85452c" if coeff != "0" else "#53595f")
ax.text(.28, -.79, "sum", ha="right", va="center", fontsize=9)
ax.set(xlim=(-.95, 6.65), ylim=(-1.08, 2.95))
ax.axis("off")
fig.savefig(out / "prefix.pdf", facecolor="white")
plt.close(fig)
