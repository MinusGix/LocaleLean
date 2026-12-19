"""Build the illustrated guide with Python 3, reportlab, fontconfig and DejaVu fonts.

Run python3 docs/showcase.py from any directory. Literata 36pt is optional.
Diagrams are vector drawings. Distances are in points from the top left.
"""
from pathlib import Path
from subprocess import check_output

from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

OUT = Path(__file__).resolve().parents[1] / "output/pdf/LocaleLean.pdf"
OUT.parent.mkdir(parents=True, exist_ok=True)
PAGES = 19
W, H = 600, 780
ink, paper, gray = "#152F37", "#FFFDF6", "#45606A"
teal, orange, sand, mint = "#006F68", "#B73F23", "#FFD19B", "#90E0C4"
pale, pink = "#D7EFE6", "#FFE1CC"
for name, face in [
    ("Text", "DejaVu Sans"), ("Bold", "DejaVu Sans:style=Bold"),
    ("Mono", "DejaVu Sans Mono"), ("Title", "Literata 36pt,DejaVu Serif"),
]:
    file = check_output(["fc-match", "-f", "%{file}", face], text=True)
    pdfmetrics.registerFont(TTFont(name, file))

c = canvas.Canvas(str(OUT), pagesize=(W, H), invariant=True, pageCompression=True)
c.setTitle("What survives without points?")
c.setAuthor("LocaleLean")
c.setSubject("An illustrated introduction to locales, probability and lower-real integration")


def txt(x, y, s, size=12, font="Text", color=ink, center=False):
    w = pdfmetrics.stringWidth(s, font, size)
    left = x - w/2 if center else x
    assert left >= 0 and left + w <= W - 12, (s, left+w)
    c.setFillColor(HexColor(color))
    c.setFont(font, size)
    c.drawString(left, H-y, s)


def para(y, s, size=13, width=500, x=50, color=ink):
    line = ""
    for word in s.split():
        longer = (line + " " + word).strip()
        if pdfmetrics.stringWidth(longer, "Text", size) > width:
            txt(x, y, line, size, color=color)
            y += size*1.54
            line = word
        else:
            line = longer
    txt(x, y, line, size, color=color)
    return y


def line(x, y, u, v, color=gray, weight=1):
    c.setLineWidth(weight)
    c.setStrokeColor(HexColor(color))
    c.line(x, H-y, u, H-v)


def box(x, y, w, h, fill):
    c.setFillColor(HexColor(fill))
    c.rect(x, H-y-h, w, h, stroke=0, fill=1)


def dot(x, y, r, fill):
    c.setFillColor(HexColor(fill))
    c.circle(x, H-y, r, stroke=0, fill=1)


def start(n, topic, title, intro):
    c.bookmarkPage(topic)
    c.addOutlineEntry(title, topic)
    box(0, 0, W, H, paper)
    txt(50, 42, "LocaleLean    /    " + topic, 10, "Bold", teal)
    txt(509, 42, f"{n:02d} / {PAGES:02d}", 9, "Mono", gray)
    line(50, 58, 550, 58)
    txt(50, 112, title, 30, "Title")
    last = para(153, intro)
    assert last < 222


def end(label, source, url=None):
    line(50, 710, 550, 710)
    txt(50, 733, label, 9, "Bold", teal)
    txt(50, 752, source, 10, "Mono" if not url else "Text", gray)
    if url:
        c.linkURL(url, (49, H-757, 550, H-739), relative=0, thickness=0)
    c.showPage()


# 1. A cover whose branching geometry is reused on the probability pages.
box(0, 0, W, H, ink)
txt(48, 52, "LocaleLean    /    A visual introduction", 11, "Bold", mint)
txt(45, 144, "What survives", 48, "Title", paper)
txt(45, 205, "without points?", 48, "Title", paper)
for level in range(8):
    dy = 36
    y = 263 + level*dy
    for i in range(2**level):
        x = 48 + (i+0.5)*504/2**level
        color = sand if i == 2**level-1 else mint
        if level:
            parent = 48 + (i//2 + 0.5)*504/2**(level-1)
            line(parent, y-dy, x, y, color, max(0.6, 2-level*0.23))
        dot(x, y, 3.4-level*0.32, color)
txt(48, 593, "Follow the gold branch. Every toss comes up tails.", 16, "Title", paper)
txt(48, 621, "Can we keep the odds and lose every sequence?", 16, "Title", paper)
para(674, "Imagine watching a coin flip forever. You can recognise a win after a few tosses. Can you know the odds without ever seeing a complete run? One small bet takes us from that question to a different way of describing space.", 13, color=mint)
c.showPage()

# 2. Start with a test the reader can perform.
start(2, "Observation", "How long would you wait?",
      "A friend flips a coin behind a screen and calls out the results. You can ring a bell as soon as you hear heads. Now try the reverse. When could you safely ring a bell to say that heads will never come?")
for row, bits in enumerate(["TTHTHT", "TTTTTT"]):
    y = 272 + row*100
    for j, bit in enumerate(bits):
        x = 76 + 52*j
        fill = teal if bit == "H" else pale
        if row == 0 and j > 2:
            fill = "#EEEEEA"
        dot(x, y, 19, fill)
        color = paper if fill == teal else gray
        txt(x, y+5, bit, 14, "Bold", color, True)
    txt(371, y+5, "…", 17, center=True)
    txt(402, y+5, ["Ring on toss 3", "Keep listening"][row], 12, "Bold", [teal, orange][row])
txt(50, 445, "An open is a test you can pass", 20, "Title")
para(483, "Here, passing an open test takes only a finite observation. “A head occurs” is open. One head is enough to ring the bell. The all-tails run never gives you enough evidence to rule out a later head.")
para(580, "We usually start with complete runs, called points, and group them into events. A locale starts with the tests. It records which can pass together, which imply others, and which alternatives cover all cases. A point must answer consistently and pass at least one test in each cover.")
end("THE BASIC IDEA", "A test and its opposite are both open only when either answer can be confirmed.")

start(3, "The random locale", "Probability without points",
      "Pick a run of fair tosses in advance. Your chance of matching its first ten tosses is 1 in 1,024. For twenty it drops below 1 in a million. The chance of matching the entire infinite run is zero.")
txt(50, 257, "Suppose a point gives these answers", 12, "Bold", teal)
bits = "HTTHTH"
for i, bit in enumerate(bits):
    x = 80 + i*74
    if i:
        line(x-57, 304, x-17, 304)
    line(x, 304, x, 376, orange, 1.2)
    dot(x, 304, 17, teal)
    txt(x, 309, bit, 13, "Bold", paper, True)
    dot(x, 376, 14, pink)
    txt(x, 381, "H" if bit == "T" else "T", 13, "Bold", orange, True)
txt(522, 309, "…", 19)
txt(522, 381, "…", 19)
txt(50, 427, "Every answer below the line contradicts this point.", 12, "Bold", orange)
txt(50, 488, "What if every sure event must hold?", 19, "Title")
para(526, "In probability we often ignore exceptions of probability zero. Simpson’s random locale Ran(μ) builds this into the tests. An open event of probability one counts as the whole space.")
para(608, "Take the run above. “Some toss differs from this run” has probability one. A point must therefore choose at least one opposite answer below, contradicting its own choices. No point survives. The total probability is still one.")
end("LEAN    /    CantorSpace", "randomOpens_no_points    ·    randomValuation_faithful")

start(4, "The bet", "When is the first heads?",
      "You win one coin if the first heads comes on an odd toss. H wins immediately. TH loses. TTH wins. Every extra pair of tails makes the next winning pattern a quarter as likely.")
for i in range(6):
    x = 83+i*78
    line(x, 285, min(x+78, 532), 285)
    line(x, 285, x, 349, teal if i%2 == 0 else orange, 1.5)
    dot(x, 285, 4, ink)
    txt(x+39, 273, "T", 11, "Bold", gray, True)
    dot(x, 349, 18, teal if i%2 == 0 else orange)
    txt(x, 354, "H", 14, "Bold", paper, True)
    txt(x, 396, f"1/{2**(i+1)}", 13, "Mono", ink, True)
    txt(x, 420, "WIN" if i%2 == 0 else "LOSE", 9, "Bold", teal if i%2 == 0 else orange, True)
txt(548, 290, "…", 17, center=True)
txt(300, 481, "1/2  +  1/8  +  1/32  +  · · ·  =  2/3", 23, "Title", teal, True)
para(534, "Ordinary probability gives the right odds. But try assigning a win or a loss to the all-tails run. However long you watch, both answers remain possible, each with positive probability. Neither assignment makes the payoff continuous.")
para(625, "In Ran(μ) the two tests “win” and “lose” already cover everything. This makes the payoff continuous there. No continuous yes-or-no rule on the original runs can reproduce it, even allowing zero-probability errors.")
end("LEAN    /    CantorSpace", "randomOddHeads_expectation    ·    randomOddHeads_no_lift")

# 5. One-sided information.
start(5, "Lower reals", "What can you certify?",
      "Keep all the original runs this time. Give the all-tails run a payoff of zero. We can confirm a win as soon as the first heads lands on an odd toss. We still cannot always confirm a loss. How much can we compute anyway?")
txt(50, 252, "A payoff of zero or one", 12, "Bold", gray)
for i, (q, answer, fill) in enumerate([("Above −1?", "Always", pale),
                                       ("Above ½?", "Only on a win", sand),
                                       ("Above 1?", "Never", "#E8EBE5")]):
    y = 275 + i*53
    txt(50, y+25, q, 16, "Title")
    box(222, y, 328, 36, fill)
    txt(238, y+23, answer, 12, "Bold")
txt(50, 500, "You can raise a floor as evidence arrives", 18, "Title")
para(537, "A continuous real payoff lets you test both “above” and “below”. A lower real keeps just the “above” tests. It can describe a guaranteed amount that grows as you learn more, even if you never know the final amount.")
para(635, "For a bet paying one coin on an open event, every threshold from zero up to, but excluding, one tests the same event. Its expected payoff is exactly the probability of that event.")
end("LEAN    /    Open indicators", "LowerFunction.indicator    ·    layerIntegral_indicator")

# 6. Partial expectations and their common limit.
start(6, "Increasing limits", "Stop after a few tosses",
      "Start with a cheaper bet. Pay only if the first toss is heads. Next, also pay for two tails followed by heads. Keep adding odd tosses. Each version honours all earlier wins.")
left, right = 152, 507
scale = (right-left)/(2/3)
for i, label in enumerate(["1/2", "5/8", "21/32", "85/128"]):
    y = 260 + 50*i
    txt(50, y+5, f"To toss {2*i+1}", 12, "Bold", gray)
    a = 0
    for j in range(i+1):
        width = scale * .5 * .25**j
        box(left+a, y-11, width, 22, teal if j == 0 else orange)
        a += width
    txt(left+a-9-pdfmetrics.stringWidth(label, "Mono", 12), y+4, label, 12, "Mono", paper)
line(right, 232, right, 439, ink, 1.3)
txt(right, 222, "2/3", 12, "Bold", ink, True)
txt(50, 466, "Each orange extension adds the chance of a later win.", 11, "Text", gray)
txt(50, 516, "Why the averages reach the right answer", 18, "Title")
para(552, "The running payoff can only go up. If its limit is above a threshold, some finite stage already exceeded it. So the test for the limit is simply “at least one stage passed”.")
para(638, "Monotone convergence lets us take the limit of the averages. We get the same 2/3 as before, this time on the original space. The proof works even on spaces with no points.")
end("LEAN    /    Monotone convergence", "layerIntegral_supSeq    ·    oddBet_iSup    ·    oddBet_pullback")

start(7, "Integration", "Why turn the strips sideways?",
      "Choose a number uniformly between zero and one. You win that many coins. Ordinary calculus gives an average of ½, the area of the triangle below the diagonal. Our first method in Lean gave zero. What went wrong?")
for left, n, label in [(77, 4, "4 strips     3/8"), (347, 16, "16 strips     15/32")]:
    w, top = 164, 253
    for i in range(1, n):
        box(left+i*w/n, top+w-i*w/n, w-i*w/n, w/n-1.1, teal if i%2 else "#51AB95")
    line(left, top+w, left+w, top, orange, 1.8)
    line(left, top, left, top+w)
    line(left, top+w, left+w, top+w)
    txt(left-15, top+5, "1", 10)
    txt(left-15, top+w+10, "0", 10)
    txt(left+w-3, top+w+15, "1", 10)
    txt(left+w/2, 463, label, 12, "Mono", teal, True)
txt(50, 514, "The first method asked for too much", 18, "Title")
para(552, "It cut the interval into regions where both membership and nonmembership could be confirmed. An interval is connected. At a cut, any tiny error could change the answer. So only constant steps qualified. Since the payoff at zero is zero, the best lower estimate was zero.")
para(646, "Instead, at height q ask only “is the payoff above q?” The answer covers a length of 1 − q. Multiply each length by the strip height and add. As the strips thin, their area approaches ½.")
end("LEAN    /    IntervalExample.strict_gap", "Horizontal sums follow Steven Vickers, A localic theory of lower and upper integrals, Def. 9  ↗",
    "https://sjvickers.github.io/integration.pdf#page=9")


# 8. The same finite sum, read by outcome and by threshold.
start(8, "Checking the answer", "Count the same coins twice",
      "Four equally likely outcomes pay 1½, 3½, 4½ and 2½ coins. First credit only whole coins. Read up each column to see how much one outcome pays. Read across each row to see how many outcomes pay at least that much.")
heights = [1, 3, 4, 2]
for i, height in enumerate(heights):
    x = 87 + i*72
    for j in range(height):
        box(x, 387-j*39, 60, 34, teal if j%2 == 0 else "#318F85")
    box(x, 404-height*39, 60, 17, sand)
    txt(x+30, 447, str(height), 14, "Mono", teal, True)
for j, count in enumerate([4, 3, 2, 1]):
    y = 404-j*39
    line(371, y, 395, y, gray)
    txt(406, y+4, f"{count} out of 4", 12, "Bold", gray)
txt(87, 484, "By outcome", 11, "Bold", teal)
txt(211, 484, "(1 + 3 + 4 + 2) / 4 = 2½", 14, "Mono")
txt(87, 512, "By threshold", 11, "Bold", teal)
txt(211, 512, "¼ × (4 + 3 + 2 + 1) = 2½", 14, "Mono")
para(557, "The gold halves bring the true average to 3. With finer thresholds we count more of each payoff. Even a strict test can get arbitrarily close to the full amount from below.")
para(639, "For open “above” tests and a Borel measure, Lean proves that we get the usual Lebesgue integral. We can still count by rows when there are no individual outcomes to put in columns.")
end("LEAN    /    Comparison with mathlib", "layerIntegral_eq_lintegral    ·    LowerFunction.equivLowerSemicontinuous")

# 9. Two dependent bets, grouped by which coins are paid.
start(9, "Addition", "What if both bets pay?",
      "Keep the bet on the first heads coming on an odd toss. Add a second bet that pays one coin if the first toss is tails. They depend on the same tosses. Can we still add their averages?")
x0, unit = 168, 63
for first, count, label, fraction in [(0, 3, "Odd only", "1/2"), (3, 1, "Both", "1/6"),
                                      (4, 2, "Tails only", "1/3")]:
    center = x0 + unit*(first + count/2)
    txt(center, 250, label, 11, "Bold", gray, True)
    txt(center, 275, fraction, 14, "Mono", ink, True)
for i, (label, first, count, color) in enumerate([("Odd first head", 0, 4, teal),
                                                  ("Tails on toss 1", 3, 3, orange)]):
    y = 294 + 51*i
    txt(50, y+27, label, 12, "Bold", color)
    for j in range(6):
        box(x0+j*unit, y, unit-3, 46, color if first <= j < first+count else "#EBEEE8")
txt(50, 422, "Each column represents one sixth of the probability.", 11, "Text", gray)
txt(300, 486, "2/3  +  1/2  =  1  +  1/6  =  7/6", 22, "Title", teal, True)
para(535, "Every run earns a coin. An opening head wins the first bet. An opening tail wins the second. Both pay if the first heads comes on an odd toss after toss one. The chance of that is 2/3 minus 1/2, or 1/6.")
para(631, "Count by bet or count by coin and the answer is the same. Lean proves this even when the payoffs grow through infinitely many steps. The proof uses only the tests and their weights, so it works without points.")
end("LEAN    /    Additivity", "layerIntegral_add    ·    CantorSpace.oddHeads_bonus_integral")

# 10. Reweight the same six columns to condition on an opening tail.
start(10, "Change of density", "The first toss was tails",
      "You hear the first result. Tails! What are your chances now of winning the original bet on an odd first head? We can read the answer from the same six columns.")
txt(50, 244, "Before", 12, "Bold", gray)
txt(50, 267, "4 of 6 win", 12, "Text", teal)
for j in range(6):
    x = x0 + j*unit
    box(x, 228, unit-3, 52, pale if j < 3 else teal if j == 3 else "#EBEEE8")
    txt(x+(unit-3)/2, 259, "H" if j < 3 else "T", 16, "Bold",
        paper if j == 3 else gray, True)
    if j < 3:
        line(x+7, 274, x+unit-10, 234, orange, 2)
for j in range(4):
    line(x0+(3+j)*unit-1.5, 286, x0+2*j*unit-1.5, 370, gray, 0.75)
txt(50, 397, "After tails", 12, "Bold", gray)
txt(50, 420, "1 of 3 wins", 12, "Text", teal)
for j in range(3):
    x = x0 + j*unit*2
    box(x, 376, unit*2-3, 52, teal if j == 0 else "#EBEEE8")
    txt(x+unit-1.5, 407, "Win" if j == 0 else "No win", 13, "Bold",
        paper if j == 0 else gray, True)
txt(300, 473, "The teal column grows from 1/6 to 1/3.", 16, "Title", teal, True)
para(523, "Cross out the three columns that start with heads. We’ve lost half the total probability, so double the weight of each remaining column. These weights, zero for heads and two for tails, form a density.")
para(622, "Or keep the original odds. Pay two coins when both bets win and zero otherwise. That gives the same average, twice 1/6. Lean proves the two ways of counting agree even on the random locale, where no points survive.")
end("LEAN    /    Change of density", "layerIntegral_density    ·    CantorSpace.randomOddHeads_given_tails")

# 11. Each cell is one sixth of the product probability.
start(11, "Product probability", "Rows first or columns first?",
      "This time two friends flip coins independently. You win one coin if Ada’s first head comes on an odd toss or Ben starts with tails. Even if both happen, you get just one coin.")
txt(242, 240, "Ada wins  ·  2/3", 11, "Bold", teal, True)
txt(392, 240, "Loses  ·  1/3", 11, "Bold", gray, True)
line(144, 252, 338, 252, teal, 2)
line(344, 252, 438, 252, gray, 2)
for i, label in enumerate(["Ben tails", "Ben heads"]):
    y = 264 + 71*i
    txt(50, y+29, label, 12, "Bold", gray)
    txt(50, y+49, "1/2", 11, "Mono", gray)
    for j in range(3):
        x = 144 + 100*j
        wins = i == 0 or j < 2
        box(x, y, 94, 65, teal if j < 2 else orange if wins else "#EBEEE8")
        txt(x+47, y+38, "Win" if wins else "Lose", 13, "Bold", paper if wins else gray, True)
    txt(458, y+38, ["3/6", "2/6"][i], 16, "Mono", ink)
for j in range(3):
    txt(191+100*j, 431, ["2/6", "2/6", "1/6"][j], 16, "Mono", ink, True)
txt(458, 431, "5/6", 18, "Bold", teal)
txt(300, 466, "Each box represents one sixth of the probability.", 11, "Text", gray, True)
para(507, "Count by rows. When Ben starts with tails, all three boxes win. When he starts with heads, Ada still wins two. Count by columns and Ada covers four boxes. Ben rescues one more. Either way, five of six win.")
para(608, "Usually we fix one outcome and average over the other. But the random locale has no individual outcomes to fix. Instead, we ask which tests on Ada’s side guarantee a win for enough of Ben’s side. Lean proves that either order works for every nonnegative lower-real payoff.")
end("LEAN    /    Pointfree Tonelli", "tonelli    ·    CantorSpace.eitherWins_tonelli    ·    randomProduct_no_points")

# Each row contributes the signed payout times its probability.
start(12, "Signed Fubini", "The one row we can’t average",
      "The stakes start at two coins and double each toss. Stop at Ben’s first head. If Ada has shown only tails so far, win the stake on an odd toss or lose it on an even toss. Otherwise nobody pays.")
txt(50, 239, "Ben’s first head", 11, "Bold", gray)
for j in range(5):
    txt(228+67*j, 239, str(j+1), 12, "Bold", ink, True)
for i, label in enumerate(["Payment", "Chance of payment", "Average contribution", "If Ada is all tails"]):
    y = 251 + i*41 + (15 if i == 3 else 0)
    txt(50, y+22, label, 11, "Bold", gray if i < 3 else ink)
    for j in range(5):
        sign = "−" if j % 2 else "+"
        color = orange if j % 2 else teal
        mag = 2**(j+1)
        x = 197 + j*67
        box(x, y, 62, 35, ("#EBEEE8" if i == 1 else (pink if j % 2 else pale)) if i < 3 else color)
        value = [sign+str(mag), f"1/{mag**2}", f"{sign}1/{mag}", sign+"1"][i]
        txt(x+31, y+22, value, 12, "Mono", paper if i == 3 else gray if i == 1 else color, True)
    txt(537, y+22, "…", 13, "Text", gray, True)
txt(300, 480, "1/2  −  1/4  +  1/8  −  1/16  +  …  =  1/3", 18, "Title", teal, True)
para(521, "For toss two, Ben must get tails then heads, and Ada must get two tails. That happens once in sixteen plays. Losing four coins then costs 1/4 on average. Across all tosses, the wins average 2/3 and the losses 1/3.")
para(613, "Now fix Ada’s stream at all tails. Each possible win adds one coin on average and each loss costs one. Both totals are infinite! The random quotient rules out this one stream. Lean verifies that either order of averaging the game gives 1/3.")
end("LEAN    /    Signed Fubini", "FirstHeadGame.signed_expectation    ·    exceptional_section    ·    exceptional_removed")

start(13, "Continuous representatives", "Can we bound the average?",
      "In the last game, fix Ada’s stream and average over Ben. Each tail before Ada’s first head adds a term, alternating +1 and −1. Pairs cancel. The result is one if her first head lands on an even toss and zero otherwise.")
txt(50, 243, "A new game", 18, "Title")
para(274, "If Ben’s first head comes on toss m, check Ada’s next 2m flips starting at toss m. Pay 4 raised to the power m if every one is tails. Otherwise pay zero. Here Ben’s first head comes on toss four.")
for j in range(12):
    x = 116 + j*36
    txt(x+15, 358, str(j+1), 9, "Mono", gray, True)
    for row, bits in enumerate(["TTTH········", "HTHTTTTTTTTH"]):
        y = 368+40*row
        mark = bits[j]
        active = (row == 0 and j == 3) or (row == 1 and 3 <= j < 11)
        box(x, y, 31, 34, (orange if row == 0 else teal) if active else "#EBEEE8")
        txt(x+15.5, y+23, mark, 13, "Bold", paper if active else gray, True)
txt(50, 391, "Ben", 12, "Bold", orange)
txt(50, 431, "Ada", 12, "Bold", teal)
txt(300, 479, "256 coins  ×  1/16 chance for Ben  =  16 coins", 16, "Title", teal, True)
para(520, "With Ada’s eight tails confirmed, this one possibility adds 16 coins to her average. Before seeing her flips, that block has only a 1/256 chance. Its contribution drops to 1/16. Summing over every possible m gives one coin.")
para(615, "Any finite observation settles only finitely many flips. Farther along, a long run of tails can still push the average above any bound. That possibility has positive probability, so the random quotient keeps it. No continuous function can represent this average.")
end("LEAN    /    Continuous input, unbounded average", "FirstHeadGame.game_representative    ·    RareBlocks.no_representative")

start(14, "Signed games", "A prize that needs losses",
      "Ring an alarm if Ada’s average in the last game exceeds two coins. Give her one coin if the alarm never rings. The average was one coin, so the alarm rings at most half the time. The prize is worth at least half a coin.")
txt(50, 247, "Can we play this game in finite time?", 17, "Title")
para(278, "A finite test can trigger the alarm. No finite test can guarantee silence. Instead, give Ada one coin now. Number the alarm tests and let Ben’s first head select a test. Charge Ada only if it is the first test she passes.")
for x, label in [(139, "First test passed"), (291, "Chance of selection"), (461, "Charge if selected")]:
    txt(x, 373, label, 11, "Bold", gray, True)
for i in range(3):
    y = 386 + 34*i
    for x, w, value, color in [(59, 160, str(i+1), ink), (223, 136, "1/" + str(2**(i+1)), teal),
                                (363, 186, str(2**(i+1)) + " coins", orange)]:
        box(x, y, w, 30, pink if color == orange else pale if color == teal else "#EBEEE8")
        txt(x+w/2, y+20, value, 13, "Bold", color, True)
txt(300, 516, "Each row charges one coin on average.", 16, "Title", teal, True)
para(554, "If test three is the first success, Ada keeps one coin seven times out of eight. The other time she loses seven. Her average is zero. With no alarm she always keeps the coin.")
para(633, "Check a few tests before offering the prize. If one passes, pay zero and stop. This can make expected losses as small as we like. No continuous game with the same averages can make them exactly zero.")
end("LEAN    /    An infimum no continuous game attains", "NoAlarm.game_loss_pos    ·    RandomTicket.no_alarm_game")

start(15, "Converse Fubini", "Play just one row",
      "Fubini starts with a game and computes an average. Can we start with an average we want and invent a game that produces it? On random coin streams we can, for every integrable signed quantity.")
txt(50, 242, "Suppose Ada starts with heads, tails, heads.", 14, "Bold", ink)
para(272, "We owe her three payments. Let Ben’s first head select one row. Multiply its payment by the reciprocal of the chance that Ben selects it.")
for x, label in [(126, "Payment rule"), (273, "Ben starts"), (380, "Chance"), (487, "Pay now")]:
    txt(x, 341, label, 11, "Bold", gray, True)
for j, (rule, flips, odds, payment) in enumerate([
        ("+1 if first is H", "H", "1/2", "+2"),
        ("−1/2 if second is T", "TH", "1/4", "−2"),
        ("+1/4 if third is H", "TTH", "1/8", "+2"),
        ("No payment", "TTT", "1/8", "0")]):
    y = 353 + 34*j
    color = [teal, orange, teal, gray][j]
    box(50, y, 156, 30, [pale, pink, pale, "#EBEEE8"][j])
    txt(128, y+20, rule, 12, "Text", color, True)
    for k, toss in enumerate(flips):
        x = 233 + 28*k
        dot(x+11, y+15, 11, teal if toss == "H" else "#EBEEE8")
        txt(x+11, y+19, toss, 10, "Bold", paper if toss == "H" else gray, True)
    txt(380, y+20, odds, 13, "Mono", ink, True)
    txt(487, y+20, payment, 14, "Bold", color, True)
txt(300, 524, "Expected payment   =   1 − 1/2 + 1/4   =   3/4", 17, "Title", teal, True)
para(566, "The same trick works with infinitely many rows. The first head picks a finite row. We only have to check the rule for that row, however many other payments there might be.")
para(646, "Lean proves that every signed quantity in L¹ can be written this way. Its L¹ norm is the lowest cost we can approach, counting gains and losses at their full size. The alarm game shows why we might never reach it.")
end("LEAN    /    From an integrable average to a continuous game", "SignedLayer.completionEquiv    ·    SignedLayer.norm_lt_iff_game")

start(16, "Martingales", "Would you sell for 99 cents?",
      "Return to the coin Ada wins if the alarm never rings. After each toss, quote a price for that prize. The price is the chance of silence given the flips so far. The two possible next prices average to today’s price. That makes the prices a martingale.")
txt(50, 258, "A late report can put the price above 99 cents.", 16, "Title")
txt(50, 294, "Chances after that report", 11, "Bold", gray)
box(50, 310, 500, 36, teal)
box(546, 310, 4, 36, orange)
txt(64, 334, "No alarm     more than 99%", 13, "Bold", paper)
line(548, 349, 548, 367, orange, 1.3)
line(548, 367, 530, 367, orange, 1.3)
txt(363, 371, "Alarm     less than 1%", 12, "Bold", orange)
para(412, "That thin orange sliver never quite disappears. However much Ada has seen, some longer report will confirm an alarm and send the price to zero. Even a price above 99 cents can still collapse.")
txt(50, 508, "How can the price settle?", 18, "Title")
para(543, "Ordinarily we might follow the price along one infinite sequence of flips. Here there are no such points. We can still circle every finite report where the price moves too far after a given time.")
para(628, "Lean proves that by waiting long enough we can make the total chance of the circled reports as small as we like. The prices also recover the prize in L¹, so their average absolute error tends to zero.")
end("LEAN    /    Stable prices with no safe prefix", "NoAlarm.recovers_prize   ·   NoAlarm.almost_uniform   ·   NoAlarm.late_swing")

start(17, "Almost sure convergence", "Where did the coin go?",
      "Start with one coin. On tails, double your money. On heads, lose it all. After four tosses the only winning report is TTTT. It pays 16 coins with probability 1/16. The expected payout is still one coin.")
for j in range(5):
    x = 50 + 104*j
    w, h = 80 / 2**j, 9 * 2**j
    txt(x+40, 241, ["Start", "T", "TT", "TTT", "TTTT"][j], 12, "Bold", ink, True)
    box(x, 420-h, w, h, orange)
    box(x, 420-min(18, h), w, min(18, h), teal)
    line(x, 421, x+80, 421)
    txt(x+w/2 + (6 if j == 4 else 0), 409-h, str(2**j), 12, "Bold", ink, True)
    txt(x+40, 443, ["1", "1/2", "1/4", "1/8", "1/16"][j], 12, "Mono", gray, True)
txt(300, 472, "Width × height   =   chance × payout   =   one coin", 15, "Title", ink, True)
box(50, 498, 11, 11, teal)
txt(69, 508, "Payout capped at two coins", 11, "Bold", teal)
box(328, 498, 11, 11, orange)
txt(347, 508, "Amount above the cap", 11, "Bold", orange)
para(547, "With the cap, the teal area shrinks to zero. The same happens with any fixed cap. Without a cap the average stays at one, so the average distance from zero never shrinks.")
para(626, "Yet zero is the almost sure limit. Set aside the report of ten initial tails. That costs less than one chance in a thousand. Everywhere else the game has already ended at zero. Wait longer to shrink the exception further.")
end("LEAN    /    Almost sure convergence without convergence in average distance",
    "Martingale.almost_sure    ·    DoubleOrNothing.almost_sure_zero")

start(18, "Beyond probability", "A list that can’t exist",
      "Imagine a list that includes every real number. No completed list can do it. But give me any finite set of entries and name a real you want to see. I can always put it in a free slot.")
for i in range(6):
    txt(88+i*81, 254, str(i), 11, "Mono", gray, True)
for y, entries in [(270, ["π", "", "√2", "", "0", ""]), (374, ["π", "", "√2", "e", "0", ""])]:
    for i, entry in enumerate(entries):
        x = 52+i*81
        box(x, y, 72, 50, pink if entry == "e" else pale if entry else "#EBEEE8")
        txt(x+36, y+33, entry or "·", 21, "Text", orange if entry == "e" else teal, True)
    txt(546, y+31, "…", 16, center=True)
line(331, 325, 331, 368, orange, 1.5)
txt(345, 351, "One way to include e", 11, "Bold", orange)
txt(50, 483, "One request at a time", 19, "Title")
para(518, "The locale starts with tests like “slot 3 contains e”. Each slot must hold exactly one number. For each number, the tests that put it in slot 0, slot 1, slot 2 and so on must cover all possibilities together.")
para(620, "A point would settle every entry at once, giving a surjection from the natural numbers onto the reals. Cantor proved this impossible. The rules still give a nonempty locale. They preserve the local choices without producing a completed list.")
end("BACKGROUND    /    Full frames", "Graham Manuell, Pointfree topology in constructive mathematics, Example 2.5  ↗",
    "https://arxiv.org/pdf/2304.06000#page=14")

start(19, "Banach–Tarski", "Where the pieces overlap",
      "A solid ball can be partitioned into finitely many sets and reassembled by rigid motions into two copies. Why can’t we just add up the volumes of the pieces?")
for j, (x, y) in enumerate([(143, 338), (414, 338)]):
    txt(x + 28, 254, ["As sets", "As parts of a locale"][j], 12, "Bold", gray, True)
    gap = 64 if not j else 35
    for sign, fill in [(-1, teal), (1, orange)]:
        dot(x+28+gap*sign, y, 57, fill)
    if j:
        c.saveState()
        p = c.beginPath()
        p.circle(x+28-gap, H-y, 57)
        c.clipPath(p, stroke=0)
        dot(x+28+gap, y, 57, sand)
        q = c.beginPath()
        q.circle(x+28+gap, H-y, 57)
        c.clipPath(q, stroke=0)
        for dy in range(-65, 70, 6):
            line(x, y+dy, x+55, y+dy-32, ink, 0.7)
        c.restoreState()
    for sign, letter in [(-1, "A"), (1, "B")]:
        txt(x+28+max(gap, 48)*sign, y+5, letter, 15, "Bold", paper, True)
    txt(x+28, 424, ["No common point", "Overlap without points"][j], 11, "Text", gray, True)
txt(300, 456, "The hatched part carries volume even though it contains no points.", 10, "Text", gray, True)
txt(50, 508, "Which pieces can we add?", 18, "Title")
para(544, "In ordinary geometry some pieces are so tangled that standard volume cannot measure them. In the localic account we can give every piece a volume. But a piece now carries the structure of its open tests as well as its points.")
para(636, "The classical rearrangement still works for sets. As parts of a locale, some pieces overlap in a region with no points, like the coin example. Adding the individual volumes counts that region twice.")
end("BACKGROUND    /    Measure on sublocales", "Alex Simpson, Measure, randomness and sublocales, §4  ↗",
    "https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/Frames%2BLocales/Simpson2012MeasureRandomness%2BSublocales.pdf#page=9")

assert c.getPageNumber() == PAGES + 1
c.save()
